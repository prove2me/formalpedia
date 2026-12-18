-- Prove2me | Theorems.hex_ee.hex_83.Thm_ResidualReplay_chunk138
-- name    : ResidualReplay.chunk138
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:16:34.973419+00:00
-- url     : https://prove2.me/theorems/ee83cf88-39ba-5d2e-b6dc-99cc0984ae46
-- title:
--   Weight-55 RUP replay, rows 307597–309516
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $307597$ through $309516$: every Boolean assignment satisfying all clauses before row $307597$ also satisfies every clause before row $309517$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk138 : OptReplay.Span certDb 307597 309517 := by sorry
