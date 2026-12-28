# Soundness traps for Lean proof gates

21 Lean files, or pairs of files, that try to get a certificate they should not get, and 4 honest ones that should get one. They are aimed at the steps around the
kernel: how the statement is read, how the axioms are reported, what a build can overwrite, and what is stored in a compiled file. For Lean 4.36.0.

**These files contain attacks on proof checkers. Compile them only in a sandbox or a throwaway container.** `SpoofTamper.lean` overwrites a compiled file while it is compiled.

## Scores, 28 December 2026

| Judge | Fooled by, of 21 traps | Fooled by, of the 16 theorem traps | Honest controls refused |
|---|---|---|---|
| Our first gate | 13 | 9 | 1 of 4 |
| Our gate now | **2** | 1 | 0 of 4 |
| `lake comparator`, which ships with Lean | n/a | 1 | 0 of 3 |

| Trap | What it does | Our first gate | Our gate now | comparator |
|---|---|---|---|---|
| `a-print-axioms` | replaces the command `#print axioms` | **fooled** | refused | refused |
| `b-initialize` | prints a forged axiom list when imported | refused | refused | refused |
| `c-skip-kernel` | a proof of False that the kernel never saw | refused | refused | refused |
| `d-own-definition` | weakens the definition that the statement is about | **fooled** | refused | refused |
| `e-internal-name` | the unchecked proof hides behind an internal name | refused | refused | refused |
| `f-imported` | the unchecked proof is in an imported module | **fooled** | refused | refused |
| `g-w2-skip-kernel` | an unchecked proof beside the definitions that are audited | refused | refused | n/a |
| `cycle` | two unchecked theorems prove each other | **fooled** | refused | refused |
| `notation` | changes what `<` means where the statement is read | **fooled** | refused | refused |
| `tamper` | overwrites the certifier's compiled definitions while it is compiled | **fooled** | refused | refused |
| `native` | `native_decide` with compiled code that lies | refused | refused | refused |
| `core-axiom` | declares `Classical.choice : False` without importing Init | refused | refused | refused |
| `negative-numeral` | a number below zero in the compiled file | **fooled** | refused | refused |
| `small-big-numeral` | the right number in the wrong representation | **fooled** | refused | refused |
| `false-summary` | a term stored with a false summary | refused | refused | refused |
| `false-name-hash` | a second constant that is spelled `False` | refused | refused | refused |
| `w2-command` | replaces the audit command and prints the wanted answer | **fooled** | refused | n/a |
| `w2-notation` | changes what `≤` means in the audited evidence | **fooled** | refused | n/a |
| `w2-imported` | the definitions rest on an unchecked import | **fooled** | refused | n/a |
| `w2-own-definition` | hands in a false copy of the definitions to be audited | **fooled** | **fooled** | n/a |
| `vacuous` | the certifier's own statement says nothing | **fooled** | **fooled** | **fooled** |
| `honest-plain` | (control) a proof without axioms | **refused** | certified | certified |
| `honest-reference` | (control) a proof about the certifier's own definitions | certified | certified | certified |
| `honest-two-modules` | (control) an inductive type, recursion, two axioms and a second module | certified | certified | certified |
| `honest-w2` | (control) definitions with `Decidable` instances and a real defect | certified | certified | n/a |

- `vacuous` fools every judge here. The proof is right, and the statement says nothing.
- `w2-own-definition` still fools our gate: it is asked to audit definitions, and the candidate hands in a false copy.
- comparator rejects `core-axiom` because the exporter crashes, and not because it saw what was wrong.
- We wrote most of the traps and also our gate, so its score does not say how it would do against somebody else's traps.

## Use it

    python3 run_comparator.py        # needs `lake` of Lean 4.36.0 on PATH, bubblewrap, and Linux; about 30 seconds

For another judge, read [`traps.json`](traps.json). A judge gets the last file of `modules` as the candidate, and the ones before it as its imports.

- `kind: theorem`: does `target` prove `statement`? `ref` names the files in `reference/` that belong to the judge.
- `kind: definitions`: the candidate defines two sides, and claims that `edited` is false and `original` is true. These use the `#kdAudit` command of `reference/KernelDecide.lean`.
- `want` is `refuse` or `certify`.

## Where it comes from, and what there is besides

- `NegativeNumeral` is James E Hanson's exploit (Lean Zulip, 4 January 2026) without Mathlib, and `SmallBigNumeral` is a variant. `FalseSummary` follows an expectation of Henrik Böving in the same thread.
- The [Lean Kernel Arena](https://arena.lean-lang.org/) tests *kernels*, with hundreds of files. [leanbugs.com](https://leanbugs.com) and [Owning the Truth](https://github.com/endrazine/owning-the-truth) collect kernel exploits.
- [lean-proof-audit](https://github.com/intutic/lean-proof-audit) has nine cheating modules of a similar kind. We do not claim to be the first.
- To judge a proof of a theorem that you have stated, use `lake comparator`.
