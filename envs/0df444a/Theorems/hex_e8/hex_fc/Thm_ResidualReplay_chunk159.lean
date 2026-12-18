-- Prove2me | Theorems.hex_e8.hex_fc.Thm_ResidualReplay_chunk159
-- name    : ResidualReplay.chunk159
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:25:41.76282+00:00
-- url     : https://prove2.me/theorems/e8fcde02-f08f-5a63-ab11-dc1131e48eb0
-- title:
--   Weight-55 RUP replay, rows 344717–346316
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $344717$ through $346316$: every Boolean assignment satisfying all clauses before row $344717$ also satisfies every clause before row $346317$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk159 : OptReplay.Span certDb 344717 346317 := by sorry
