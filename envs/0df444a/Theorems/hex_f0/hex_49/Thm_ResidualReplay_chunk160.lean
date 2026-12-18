-- Prove2me | Theorems.hex_f0.hex_49.Thm_ResidualReplay_chunk160
-- name    : ResidualReplay.chunk160
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:31:03.231305+00:00
-- url     : https://prove2.me/theorems/f049e9fe-7ee3-5e93-a56c-5f7dc3b32105
-- title:
--   Weight-55 RUP replay, rows 346317–347916
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $346317$ through $347916$: every Boolean assignment satisfying all clauses before row $346317$ also satisfies every clause before row $347917$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk160 : OptReplay.Span certDb 346317 347917 := by sorry
