-- Prove2me | Theorems.hex_ec.hex_48.Thm_GlobalTheory_CompanionTheory_GaussLam_Left_real_apply_eq_actE_real_inv_mul
-- name    : GlobalTheory.CompanionTheory.GaussLam.Left.real_apply_eq_actE_real_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:40.112525+00:00
-- url     : https://prove2.me/theorems/ec488b28-c916-5f91-b3f6-2dc084d40c8a
-- title:
--   Left: real apply eq act E real inv mul
-- statement:
--   The Left construction uses the real apply eq act E real inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquare.lean#L49-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquare.lean#L49-L130

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_a4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Left
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.GaussLam.Left.real_apply_eq_actE_real_inv_mul [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    (χ : AddChar F Circle) (hχ : Continuous χ) (hχ1 : χ ≠ 1) (σ : E ≃ₐ[F] E) {Φ : E → ℂ}
    (hΦ : Φ ∈ SBE E) {g : F → ℂ} (hg : g ∈ schwartzBruhat F) :
    ∫ a, g a * ∫ u, (χ (a * Algebra.norm F u) : ℂ) * FTE E χ σ Φ u ∂muE E χ ∂selfDualMeasure χ =
      ∫ z, Φ z * localFourier (muE E χ) (chE E χ)
        (fun x : E => localFourier (selfDualMeasure χ) χ g (Algebra.norm F x)) (σ.symm z) ∂muE E χ := by sorry
