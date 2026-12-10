-- Prove2me | Theorems.hex_f7.hex_47.Thm_UnitalMIP_povm_outcome_re_nonneg
-- name    : UnitalMIP.povm_outcome_re_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:32:24.051522+00:00
-- url     : https://prove2.me/theorems/f7471893-9ea8-55ef-8bd9-6ca01688296f
-- title:
--   Lemma `UnitalMIP.povm_outcome_re_nonneg`
-- statement:
--   The Lean lemma `UnitalMIP.povm_outcome_re_nonneg`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   0 ≤ (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.povm_outcome_re_nonneg {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : ρ.PosSemidef)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB)
    (x : X) (y : Y) (a : A) (b : B) : 0 ≤ (Matrix.trace (Matrix.kronecker (povmMats SA x a) (povmMats SB y b)ᵀ * ρ)).re := by sorry
