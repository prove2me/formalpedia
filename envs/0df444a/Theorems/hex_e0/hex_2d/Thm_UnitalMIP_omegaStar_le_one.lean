-- Prove2me | Theorems.hex_e0.hex_2d.Thm_UnitalMIP_omegaStar_le_one
-- name    : UnitalMIP.omegaStar_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.477568+00:00
-- url     : https://prove2.me/theorems/e02d04af-d14a-5277-b47c-6a2329411a24
-- title:
--   Lemma `UnitalMIP.omegaStar_le_one`
-- statement:
--   The Lean lemma `UnitalMIP.omegaStar_le_one`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   omegaStar G ≤ 1
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.omegaStar_le_one {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : omegaStar G ≤ 1 := by sorry
