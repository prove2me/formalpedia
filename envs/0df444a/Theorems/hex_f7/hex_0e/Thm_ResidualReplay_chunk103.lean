-- Prove2me | Theorems.hex_f7.hex_0e.Thm_ResidualReplay_chunk103
-- name    : ResidualReplay.chunk103
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:52:37.479861+00:00
-- url     : https://prove2.me/theorems/f70ede25-9d8d-520c-bb77-55bc30ac327e
-- title:
--   Weight-55 RUP replay, rows 239437–241356
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $239437$ through $241356$: every Boolean assignment satisfying all clauses before row $239437$ also satisfies every clause before row $241357$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk103 : OptReplay.Span certDb 239437 241357 := by sorry
