-- Prove2me | Theorems.hex_e0.hex_4f.Thm_KKPSpectral_BN_orthonormal_pair_le_lambdaMax_add_lambdaSecond
-- name    : KKPSpectral.BN.orthonormal_pair_le_lambdaMax_add_lambdaSecond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:28.80579+00:00
-- url     : https://prove2.me/theorems/e04f6582-565f-5ed4-b5a9-150429544ded
-- title:
--   BN: orthonormal pair le lambda Max add lambda Second
-- statement:
--   The BN construction uses the orthonormal pair le lambda Max add lambda Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L289-L332
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Variational.lean#L289-L332

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem KKPSpectral.BN.orthonormal_pair_le_lambdaMax_add_lambdaSecond [Nontrivial n]
    (hB : B.IsHermitian) {u v : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    u ⬝ᵥ B *ᵥ u + v ⬝ᵥ B *ᵥ v ≤ lambdaMax hB + lambdaSecond hB := by sorry

alias «BN».«orthonormal_pair_le_lambdaMax_add_lambdaSecond» := KKPSpectral.BN.orthonormal_pair_le_lambdaMax_add_lambdaSecond
