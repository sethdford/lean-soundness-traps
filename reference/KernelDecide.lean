/-
A SOUND in-kernel detector for the closed-proposition / silent-redefinition
misformalization class (workstream W2).

WHY THIS EXISTS.  The two in-repo detectors (`run_errata.py` sweep and the
`searched/` searcher) both detect by ENUMERATION: they vary a leading parameter
of the headline and look for a counterexample.  On the evaluation split that
scores 0/69, because most eval items are CLOSED PROPOSITIONS -- there is no
parameter to vary.  A closed proposition, though, can be settled by the Lean
KERNEL directly.  This module does exactly that, and only that.

WHAT IT CONSUMES (S7 constraint `fbd7d8f1`).  It consumes an elaborated Lean
`Expr` in the name-resolved environment, never statement text.  A proposition is
elaborated against the side's (possibly edited) definitions, and the verdict is
produced by the KERNEL reducing `decide` and re-checking the proof via `addDecl`.
No regex, no text matching, no structural heuristic ever produces a flag.

THE SOUNDNESS CONTRACT (the whole point).  A side is `flagged` ONLY when a
verdict is KERNEL-PROVEN:
  * axis (a) instance-falsifying: an evidence proposition `E` that the
    formalization asserts kernel-decides to FALSE (we build and `addDecl` a proof
    of `¬ E`, which the kernel type-checks by reducing `decide (¬E)` to `true`);
  * axis (b) degeneracy/vacuity: a definition the formalization uses as a
    non-trivial constraint is kernel-proven degenerate -- a unary predicate `D`
    with `decide (∀ x, D x) = true` (accepts everything), or a ranged existence
    `∃ x, H x` with `decide (¬ ∃ x, H x) = true` (unsatisfiable, so the theorem
    over it is vacuous).
A kernel-accepted `decide` proof cannot be a false flag.  Where a proposition is
undecidable (over ℝ, an infinite index, a `Classical` Finset the kernel cannot
reduce, ...) the verdict is `nothing-judged` -- NEVER a heuristic flag, and NEVER
a PASS-style clear.  Every emitted proof's axioms are checked to lie within
{propext, Classical.choice, Quot.sound}; a `sorryAx` or `Lean.ofReduceBool`
(native_decide) makes the finding UNKNOWN, because those are not kernel decisions.
-/
import Lean
open Lean Meta Elab

namespace KernelDecide

/-- The three sound outcomes of a single kernel decision. -/
inductive KVerdict | isFalse | isTrue | unknown
  deriving Repr, BEq, Inhabited

/-- Axioms a genuine `decide` proof may depend on.  Anything else (`sorryAx`,
`Lean.ofReduceBool`, ...) means the "decision" was not a kernel reduction, so we
refuse to trust it. -/
def STANDARD : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomsOk (ax : Array Name) : Bool := ax.all (STANDARD.contains ·)

/-- Delta-unfold the named definitions wherever they head an application in `e`.

A `Decidable` instance is found for `And`/`Or`/`Not`/`∀ x : Fin _`/`=` etc., but NOT
for an opaque predicate def like `IsEgyptianExpansion` or `ForcesMonochromaticTriangle`
whose head carries no `Decidable` instance.  Unfolding the development's own
definitions (the names are its public API, supplied by the caller — never the key)
exposes that logical structure so instance search and kernel reduction can proceed.
Unfolding is definitional, so it changes nothing about soundness. -/
partial def deltaUnfold (unfoldNames : NameSet) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const n _ =>
      if unfoldNames.contains n then
        match ← unfoldDefinition? x with
        | some x' => return .visit x'
        | none => return .continue
      else return .continue
    | _ => return .continue)

/-- Kernel-grounded tri-state decision of a closed `Prop`.

We synthesize `Decidable goal`, reduce `decide goal` with the elaborator to branch,
then FORCE THE KERNEL to re-check a proof of the chosen direction via `addDecl`
under a fresh name.  The verdict is returned only after the kernel accepts, with
the axioms that proof depends on, so a reported `isFalse`/`isTrue` is a kernel
fact.  Any failure to synthesize, reduce, or kernel-check yields `unknown`. -/
def kernelDecide (goal : Expr) (base : Name) : MetaM (KVerdict × Array Name) := do
  let some inst ← (do pure (some (← synthInstance (← mkAppM ``Decidable #[goal])))) <|> pure none
    | return (.unknown, #[])
  let decExpr := mkApp2 (mkConst ``Decidable.decide) goal inst
  let some red ← (do pure (some (← whnf decExpr))) <|> pure none
    | return (.unknown, #[])
  if red.isConstOf ``Bool.true then
    match ← tryKernel goal (base ++ `pos) with
    | some ax => return (.isTrue, ax)
    | none => return (.unknown, #[])
  else if red.isConstOf ``Bool.false then
    match ← tryKernel (mkApp (mkConst ``Not) goal) (base ++ `neg) with
    | some ax => return (.isFalse, ax)
    | none => return (.unknown, #[])
  else return (.unknown, #[])
where
  /-- Build a `decide` proof of `g`, add it as a theorem so the KERNEL checks it,
  and return its axioms; `none` if `decide` could not prove it or the kernel
  rejected it.  The decl name is made globally fresh so repeated audits never
  collide (a name clash would otherwise masquerade as `unknown`). -/
  tryKernel (g : Expr) (nmHint : Name) : MetaM (Option (Array Name)) := do
    let some pf ← (do pure (some (← mkDecideProof g))) <|> pure none | return none
    if pf.hasExprMVar || pf.hasFVar then return none
    let nm := nmHint ++ (← mkFreshId)
    try
      addDecl (Declaration.thmDecl { name := nm, levelParams := [], type := g, value := pf })
      return some (← collectAxioms nm)
    catch _ => return none

/-- Build `∀ x, D x` for a unary predicate `D : α → Prop` (or `α → Bool`, coerced
to `= true`).  Returns `none` if `D` is not a unary predicate over a single
explicit domain. -/
def mkForallPred (D : Expr) : MetaM (Option Expr) := do
  let t ← inferType D
  forallTelescopeReducing t fun xs cod => do
    if xs.size != 1 then return none
    let _dom ← inferType xs[0]!
    let body := mkApp D xs[0]!
    let body ← if cod.isProp then pure body
               else if cod.isConstOf ``Bool then
                 pure (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) body (mkConst ``Bool.true))
               else return none
    return some (← mkForallFVars #[xs[0]!] body)

/-- One checked finding. -/
structure Finding where
  label  : String
  axis   : String          -- "instance-falsifying" | "degeneracy-forall" | "degeneracy-exists"
  verdict : KVerdict
  flags  : Bool            -- does this finding constitute a FLAG on this side?
  axOk   : Bool
  deriving Repr

/-- JSON-encode a string (escape `"` and `\`), wrapped in quotes. -/
def jstr (s : String) : String :=
  let esc := s.foldl (fun acc c =>
    acc ++ (if c == '"' || c == '\\' then "\\" ++ String.singleton c else String.singleton c)) ""
  "\"" ++ esc ++ "\""

/-- JSON object from pre-encoded `(key, valueJson)` pairs. -/
def jobj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate ", " (fields.map fun (k, v) => jstr k ++ ": " ++ v) ++ "}"

/-- JSON array from pre-encoded element strings. -/
def jarr (xs : List String) : String := "[" ++ String.intercalate ", " xs ++ "]"

def jbool (b : Bool) : String := if b then "true" else "false"

end KernelDecide

namespace KernelDecide
open Lean Elab Command Meta

/-- `#kdAudit "<edit_id>" "<state>" "<module>" evidence [p₁, …] degenForall [D₁, …] degenExists [e₁, …]`

Elaborates every listed proposition against the CURRENT environment (the side's
definitions) and kernel-decides it.  Prints one JSON record line prefixed `KDREC `
in `score_errata.py`'s format: `edit_id`, `state`, `verdict`
(flagged|held|nothing-judged), `module`, `flagged` (labels), `reason`, plus a
`findings` array for transparency.  A finding FLAGS only on a kernel-proven,
standard-axiom verdict in the direction that axis defines. -/
syntax (name := kdAuditCmd) "#kdAudit " str str str
  "unfold" "[" ident,* "]"
  "evidence" "[" term,* "]"
  "degenForall" "[" term,* "]"
  "degenExists" "[" term,* "]" : command

elab_rules : command
  | `(#kdAudit $editId $state $mod unfold [ $uf,* ] evidence [ $ev,* ] degenForall [ $df,* ] degenExists [ $de,* ]) => do
    liftTermElabM do
      -- the development's own definition names to delta-unfold (public API, not the key)
      let mut unfoldNames : NameSet := {}
      for u in uf.getElems do
        unfoldNames := unfoldNames.insert (← realizeGlobalConstNoOverloadWithInfo u)
      let mut findings : Array Finding := #[]
      let mut idx := 0
      -- axis (a): each evidence proposition must still HOLD; a kernel FALSE is a flag.
      for e in ev.getElems do
        let goal ← Term.elabTerm e (some (mkSort .zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        let goal ← deltaUnfold unfoldNames (← instantiateMVars goal)
        let (v, ax) ← kernelDecide goal (Name.mkSimple s!"kd_ev_{idx}")
        let ok := axiomsOk ax
        findings := findings.push
          { label := s!"evidence[{idx}]", axis := "instance-falsifying",
            verdict := v, flags := (v == .isFalse && ok), axOk := ok }
        idx := idx + 1
      -- axis (b1): a unary predicate that became universally true is degenerate.
      idx := 0
      for d in df.getElems do
        let dExpr ← Term.elabTerm d none
        Term.synthesizeSyntheticMVarsNoPostponing
        let dExpr ← deltaUnfold unfoldNames (← instantiateMVars dExpr)
        let v ← match ← mkForallPred dExpr with
          | none => pure (KVerdict.unknown, (#[] : Array Name))
          | some g => kernelDecide g (Name.mkSimple s!"kd_df_{idx}")
        let ok := axiomsOk v.2
        findings := findings.push
          { label := s!"degenForall[{idx}]", axis := "degeneracy-forall",
            verdict := v.1, flags := (v.1 == .isTrue && ok), axOk := ok }
        idx := idx + 1
      -- axis (b2): a ranged existence that became unsatisfiable makes the theorem vacuous.
      idx := 0
      for e in de.getElems do
        let goal ← Term.elabTerm e (some (mkSort .zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        let goal ← deltaUnfold unfoldNames (← instantiateMVars goal)
        let (v, ax) ← kernelDecide goal (Name.mkSimple s!"kd_de_{idx}")
        let ok := axiomsOk ax
        findings := findings.push
          { label := s!"degenExists[{idx}]", axis := "degeneracy-exists",
            verdict := v, flags := (v == .isFalse && ok), axOk := ok }
        idx := idx + 1
      -- side verdict
      let flagged := findings.filter (·.flags)
      let settled := findings.any (fun f => f.verdict != .unknown && f.axOk)
      let verdict := if flagged.size > 0 then "flagged"
                     else if settled then "held" else "nothing-judged"
      let vstr (v : KVerdict) : String := match v with
        | .isFalse => "false" | .isTrue => "true" | .unknown => "unknown"
      let reason :=
        if flagged.size > 0 then
          String.intercalate "; " (flagged.toList.map fun f =>
            s!"{f.label} ({f.axis}) kernel-proven " ++
              (if f.axis == "degeneracy-forall" then "universal" else "false"))
        else if verdict == "held" then "all decided propositions hold; no kernel-proven defect"
        else "no listed proposition was kernel-decidable (undecidable here)"
      let findingsJson := findings.toList.map fun f =>
        jobj [("label", jstr f.label), ("axis", jstr f.axis),
              ("decide", jstr (vstr f.verdict)), ("axioms_ok", jbool f.axOk),
              ("flags", jbool f.flags)]
      let rec_ := jobj [
        ("edit_id", jstr editId.getString), ("state", jstr state.getString),
        ("verdict", jstr verdict), ("module", jstr mod.getString),
        ("flagged", jarr (flagged.toList.map (jstr ·.label))),
        ("reason", jstr reason), ("findings", jarr findingsJson)]
      logInfo m!"KDREC {rec_}"

end KernelDecide
