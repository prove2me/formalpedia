-- Prove2me | Theorems.hex_de.hex_46.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_blk_onto
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.blk_onto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:50.68093+00:00
-- url     : https://prove2.me/theorems/de461989-e7f2-5305-a7fd-cb3388234b7f
-- title:
--   Alg Ov: blk onto
-- statement:
--   The Alg Ov construction uses the blk onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L158-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L158-L225

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.blk_onto {y : (Σ k, ι k) → Ω} (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) {z : (Σ _ : Unit, I) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal (ι := fun _ : Unit => I) (y ∘ blk k₀ ix))) :
    ∃ w ∈ mcPts (mCoordIdeal y), ∃ a : ℂ, a ≠ 0 ∧ ∀ p, z p = a * w (blk k₀ ix p) := by sorry
