-- Prove2me | Theorems.hex_f2.hex_af.Thm_GlobalTheory_ZH_RatModel_exists_affine_of_mem_O
-- name    : GlobalTheory.ZH.RatModel.exists_affine_of_mem_O
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:37.884351+00:00
-- url     : https://prove2.me/theorems/f2afaded-328b-5bae-b8b5-9f403a1c77d2
-- title:
--   Rat Model: exists affine of mem O
-- statement:
--   The Rat Model construction uses the exists affine of mem O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/InducedModelMorphismCompStructureMap.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/InducedModelMorphismCompStructureMap.lean#L191-L196

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}

theorem GlobalTheory.ZH.RatModel.exists_affine_of_mem_O {z : M.Z} {x : Ω} (hx : x ∈ M.O z) {V : M.Z.Opens} (hV : z ∈ V) :
    ∃ (U : M.Z.Opens) (f : Γ(M.Z, U)), IsAffineOpen U ∧ z ∈ U ∧ U ≤ V ∧ valF M.pt U f = x := by sorry
