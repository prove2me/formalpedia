-- Prove2me | Theorems.hex_f0.hex_e6.Thm_ResidualReplay_chunk104
-- name    : ResidualReplay.chunk104
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:54:40.751615+00:00
-- url     : https://prove2.me/theorems/f0e6deee-61cd-555c-b6b4-e4e8505615b1
-- title:
--   Weight-55 RUP replay, rows 241357–243596
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $241357$ through $243596$: every Boolean assignment satisfying all clauses before row $241357$ also satisfies every clause before row $243597$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk104 : OptReplay.Span certDb 241357 243597 := by sorry
