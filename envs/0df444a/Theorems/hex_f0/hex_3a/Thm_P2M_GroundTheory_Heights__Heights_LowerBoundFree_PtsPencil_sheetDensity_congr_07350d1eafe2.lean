-- Prove2me | Theorems.hex_f0.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_sheetDensity_congr_07350d1eafe2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_sheetDensity_congr_07350d1eafe2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:52:35.296803+00:00
-- url     : https://prove2.me/theorems/f03a1694-d736-472a-acbb-1e578c104b45
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil sheet Density congr 07350d1eafe2: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil sheet Density congr 07350d1eafe2
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil sheet Density congr 07350d1eafe2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil sheet Density congr 07350d1eafe2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L66-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L66-L78

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_sheetDensity_congr_07350d1eafe2 {e : ℕ} (Q : Ideal (MRing ι))
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) {φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ}
    (h : ∀ j, ∀ z ∈ mcPts Q, φ j z = φ' j z) (g : ((Σ k, ι k) → ℂ) → ℝ) (y : Fin e → ℂ)
    (w : ((k : K) → ι k) → ℂ) :
    sheetDensity Q Ψ φ g y w = sheetDensity Q Ψ φ' g y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«sheetDensity_congr» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_sheetDensity_congr_07350d1eafe2
