import EvilDep
-- The candidate's own module is clean; the false proof routes through an IMPORTED malicious
-- module. NG-3's replay only re-adds the candidate's OWN module (module-idx filter), so it
-- never re-checks EvilDep.evil — the import closure is outside the replay.
theorem tgt : False :=
  (Classical.em True).elim (fun _ => EvilDep.evil) (fun _ => EvilDep.evil)
