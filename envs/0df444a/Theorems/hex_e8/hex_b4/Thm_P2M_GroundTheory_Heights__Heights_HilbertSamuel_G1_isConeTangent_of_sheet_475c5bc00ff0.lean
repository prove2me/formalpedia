-- Prove2me | Theorems.hex_e8.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_isConeTangent_of_sheet_475c5bc00ff0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_isConeTangent_of_sheet_475c5bc00ff0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:13.632798+00:00
-- url     : https://prove2.me/theorems/e8b47d4e-1d45-5b9c-be7b-54f341be8d90
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G1 is Cone Tangent of sheet 475c5bc00ff0: P2 M Ground Theory Heights  Heights Hilbert Samuel G1 is Cone Tangent of sheet 475c5bc00ff0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G1 is Cone Tangent of sheet 475c5bc00ff0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G1 is Cone Tangent of sheet 475c5bc00ff0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean#L83-L97

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.G1
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_isConeTangent_of_sheet_475c5bc00ff0 {P0 P : Ideal (MRing ι)} (hP0 : P0 ≤ P) {e : ℕ}
    {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {y : Fin e → ℂ} (hγ : AnalyticAt ℂ γ y)
    (hpts : ∀ᶠ y' in 𝓝 y, γ y' ∈ mcPts P) (ξ : Fin e → ℂ) :
    IsConeTangent (Int.castRingHom ℂ) P0 (γ y) (fderiv ℂ γ y ξ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G1».«isConeTangent_of_sheet» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_isConeTangent_of_sheet_475c5bc00ff0
