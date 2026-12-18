-- Prove2me | Theorems.hex_fd.hex_b3.Thm_ResidualReplay_chunk110
-- name    : ResidualReplay.chunk110
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T15:58:44.157855+00:00
-- url     : https://prove2.me/theorems/fdb349f3-8de5-5af0-859e-5962c2ad1e96
-- title:
--   Weight-55 RUP replay, rows 254157–256076
-- statement:
--   A finite satisfiability-preservation span in the Weight-55 exterior RUP refutation. It certifies derived rows $254157$ through $256076$: every Boolean assignment satisfying all clauses before row $254157$ also satisfies every clause before row $256077$. Each row uses an ordinary advanceRup theorem with kernel-checked side conditions and no metaprogramming facilities.
-- source:
--   Mechanically reconstructed from the public Weight-55 exterior RUP coverage certificate and partitioned into independently kernel-checked spans.

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

theorem ResidualReplay.chunk110 : OptReplay.Span certDb 254157 256077 := by sorry
