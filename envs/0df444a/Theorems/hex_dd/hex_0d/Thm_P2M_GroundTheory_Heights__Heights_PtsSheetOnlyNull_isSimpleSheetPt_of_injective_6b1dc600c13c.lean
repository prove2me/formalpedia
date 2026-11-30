-- Prove2me | Theorems.hex_dd.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_isSimpleSheetPt_of_injective_6b1dc600c13c
-- name    : P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_isSimpleSheetPt_of_injective_6b1dc600c13c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T14:04:33.235016+00:00
-- url     : https://prove2.me/theorems/dd0d45a1-0a3a-4701-9049-886d925988af
-- title:
--   P2 M Ground Theory Heights  Heights Pts Sheet Only Null is Simple Sheet Pt of injective 6b1dc600c13c: P2 M Ground Theory Heights  Heights Pts Sheet Only Null is Simple Sheet Pt of injective 6b1dc600c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Sheet Only Null is Simple Sheet Pt of injective 6b1dc600c13c construction uses the P2 M Ground Theory Heights  Heights Pts Sheet Only Null is Simple Sheet Pt of injective 6b1dc600c13c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSheetOnlyNull.lean#L148-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSheetOnlyNull.lean#L148-L253

import Mathlib
import Definitions.hex_5f.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSheetOnlyNull
import Definitions.hex_dd.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_77.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetOnlyNull
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
import Theorems.hex_e3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_scaleBlock_mem_zeroLocus
import Theorems.hex_49.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_segre_differentiableAt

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar IsGoodProj IsMultiHomogIdeal mcPts segre fibre IsSheet scaleBlock
  scaleBlock_mem_zeroLocus segre_differentiableAt osgood fibreFinite)
open GroundTheory.Heights₂.Heights.PtsSheetOnlyNull
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_isSimpleSheetPt_of_injective_6b1dc600c13c {P : Ideal (MRing ι)} (hP : IsArithVar P (e + 1))
    {Ψ Ψ' : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ}
    {B : Set (Fin e → ℂ)} (hB : IsOpen B)
    (hγ : ∀ y ∈ B, DifferentiableAt ℂ γ y ∧ γ y ∈ mcPts P ∧ Ψ (segre (γ y)) = Fin.cons 1 y)
    {y : Fin e → ℂ} (hyB : y ∈ B)
    (huniq : ∀ᶠ q in 𝓝 (y, segre (γ y)), q.2 ∈ fibre P Ψ q.1 → q.2 = segre (γ q.1))
    (h0 : Ψ' (segre (γ y)) 0 ≠ 0)
    (hinj : Function.Injective (fderiv ℂ (fun y' => ratio (Ψ' (segre (γ y')))) y)) :
    IsSimpleSheetPt P Ψ' ((Ψ' (segre (γ y)) 0)⁻¹ • segre (γ y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSheetOnlyNull».«isSimpleSheetPt_of_injective» := P2M_GroundTheory_Heights__Heights_PtsSheetOnlyNull_isSimpleSheetPt_of_injective_6b1dc600c13c
