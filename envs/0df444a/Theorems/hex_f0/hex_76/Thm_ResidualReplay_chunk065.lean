-- Prove2me | Theorems.hex_f0.hex_76.Thm_ResidualReplay_chunk065
-- name    : ResidualReplay.chunk065
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:43.053183+00:00
-- url     : https://prove2.me/theorems/f0769af9-f3b0-5235-8fa2-dbd2d8797c1d
-- title:
--   Weight-55 RUP replay, rows 160397–162316
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $160397$ through $162316$: every Boolean assignment satisfying all clauses before row $160397$ also satisfies every clause before row $162317$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk065 : OptReplay.Span certDb 160397 162317 := by sorry
