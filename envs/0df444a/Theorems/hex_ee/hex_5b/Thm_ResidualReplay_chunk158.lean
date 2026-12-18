-- Prove2me | Theorems.hex_ee.hex_5b.Thm_ResidualReplay_chunk158
-- name    : ResidualReplay.chunk158
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:21:26.135286+00:00
-- url     : https://prove2.me/theorems/ee5bb814-4ba7-5790-ae06-091b6c2e1e19
-- title:
--   Weight-55 RUP replay, rows 343117–344716
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $343117$ through $344716$: every Boolean assignment satisfying all clauses before row $343117$ also satisfies every clause before row $344717$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk158 : OptReplay.Span certDb 343117 344717 := by sorry
