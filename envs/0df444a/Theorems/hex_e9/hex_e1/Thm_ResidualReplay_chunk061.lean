-- Prove2me | Theorems.hex_e9.hex_e1.Thm_ResidualReplay_chunk061
-- name    : ResidualReplay.chunk061
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:31:43.624483+00:00
-- url     : https://prove2.me/theorems/e9e17e51-2010-538a-8d4e-dc27d18731bb
-- title:
--   Weight-55 RUP replay, rows 153357–154956
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $153357$ through $154956$: every Boolean assignment satisfying all clauses before row $153357$ also satisfies every clause before row $154957$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk061 : OptReplay.Span certDb 153357 154957 := by sorry
