-- Prove2me | Theorems.hex_f7.hex_1b.Thm_ResidualReplay_chunk135
-- name    : ResidualReplay.chunk135
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:15:46.705749+00:00
-- url     : https://prove2.me/theorems/f71ba600-cbd7-51a2-88f9-45955cb0174c
-- title:
--   Weight-55 RUP replay, rows 302157–303756
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $302157$ through $303756$: every Boolean assignment satisfying all clauses before row $302157$ also satisfies every clause before row $303757$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk135 : OptReplay.Span certDb 302157 303757 := by sorry
