-- Prove2me | Theorems.hex_f7.hex_20.Thm_UnitalMIP_val_le_omegaStar
-- name    : UnitalMIP.val_le_omegaStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:32:25.058412+00:00
-- url     : https://prove2.me/theorems/f72083fd-8276-5c30-851d-76eb140dcfb0
-- title:
--   Lemma `UnitalMIP.val_le_omegaStar`
-- statement:
--   The Lean lemma `UnitalMIP.val_le_omegaStar`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   val G ρ (povmMats SA) (povmMats SB) ≤ omegaStar G
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.val_le_omegaStar {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) (dA dB : ℕ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (SA : X → MIPRE.POVM A (Fin dA)) (SB : Y → MIPRE.POVM B (Fin dB))
    (hρ : QAlgorithms.IsDensityMatrix ρ) : val G ρ (povmMats SA) (povmMats SB) ≤ omegaStar G := by sorry
