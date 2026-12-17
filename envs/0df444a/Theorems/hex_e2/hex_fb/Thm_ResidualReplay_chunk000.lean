-- Prove2me | Theorems.hex_e2.hex_fb.Thm_ResidualReplay_chunk000
-- name    : ResidualReplay.chunk000
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:44:38.868395+00:00
-- url     : https://prove2.me/theorems/e2fb6171-51b3-51f7-b7e6-9b7712e2c3ee
-- title:
--   Weight-55 RUP replay, rows 20877–24396
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $20877$ through $24396$: every Boolean assignment satisfying all clauses before row $20877$ also satisfies every clause before row $24397$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk000 : OptReplay.Span certDb 20877 24397 := by sorry
