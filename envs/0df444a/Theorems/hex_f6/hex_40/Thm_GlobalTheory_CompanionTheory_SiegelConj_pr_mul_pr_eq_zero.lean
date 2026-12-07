-- Prove2me | Theorems.hex_f6.hex_40.Thm_GlobalTheory_CompanionTheory_SiegelConj_pr_mul_pr_eq_zero
-- name    : GlobalTheory.CompanionTheory.SiegelConj.pr_mul_pr_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:25:10.484155+00:00
-- url     : https://prove2.me/theorems/f640fe2c-6e99-5474-8d1a-04c771e80e33
-- title:
--   Siegel Conj: pr mul pr eq zero
-- statement:
--   The Siegel Conj construction uses the pr mul pr eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L80-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L80-L116

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
variable {R : Type} [CommRing R] {n r : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelConj.pr_mul_pr_eq_zero {X Y : Matrix (Fin n) (Fin r) R} {X' Y' : Matrix (Fin r) (Fin n) R}
    (hxx : X' * X = 0) (hyx : Y' * X = 1) (hxy : X' * Y = 1) {g : Matrix (Fin n) (Fin n) R}
    {B L : Matrix (Fin r) (Fin r) R} (hB : g * X = X * B) (hBt : B.BlockTriangular id) (hL : X' * g = L * X')
    (hLt : ∀ i j : Fin r, i < j → L i j = 0) {α β : Idx r} (h : rk β < rk α) :
    pr X Y X' Y' α * g * pr X Y X' Y' β = 0 := by sorry
