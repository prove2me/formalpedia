-- Prove2me | Theorems.hex_fb.hex_e0.Thm_ResidualReplay_chunk031
-- name    : ResidualReplay.chunk031
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:10:12.919481+00:00
-- url     : https://prove2.me/theorems/fbe07632-86aa-53a6-86eb-e6a6bca23cd6
-- title:
--   Weight-55 RUP replay, rows 96717–98636
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $96717$ through $98636$: every Boolean assignment satisfying all clauses before row $96717$ also satisfies every clause before row $98637$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk031 : OptReplay.Span certDb 96717 98637 := by sorry
