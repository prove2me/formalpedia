-- Prove2me | Theorems.hex_e7.hex_c6.Thm_GlobalTheory_SlopeGal_normAt_gal
-- name    : GlobalTheory.SlopeGal.normAt_gal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:59:14.811698+00:00
-- url     : https://prove2.me/theorems/e7c682a6-cd15-5d3b-a65e-d9f0a351a129
-- title:
--   Slope Gal: norm At gal
-- statement:
--   The Slope Gal construction uses the norm At gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L277-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L277-L304

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {K K' V V' : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field K'] [NumberField K'] [StarRing K']
  [Algebra K K'] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V'] {κ : Type} [Fintype κ] [DecidableEq κ]
  {b' : Basis κ K' V'} {X' : InfinitePlace K' → Matrix κ κ ℂ} {N : (K →+* ℂ) → V → ℝ} {N' : (K' →+* ℂ) → V' → ℝ}

theorem GlobalTheory.SlopeGal.normAt_gal (hG' : IsGram b' X' N') (hc : ∀ σ x, N ((starRingEnd ℂ).comp σ) x = N σ x)
    (φ : V →ₛₗ[algebraMap K K'] V') (ht : ∀ σ' x, N' σ' (φ x) = N (σ'.comp (algebraMap K K')) x) {j : ℕ}
    (e : Fin j → V) (g : K' ≃ₐ[K] K') (w : InfinitePlace K') (a : Fin j → K') :
    Formalism.HermitianLatticesTheory.normAt b' X' w (∑ k, g (a k) • φ (e k)) = Formalism.HermitianLatticesTheory.normAt b' X' (g⁻¹ • w) (∑ k, a k • φ (e k)) := by sorry
