-- Prove2me | Theorems.hex_df.hex_23.Thm_P2M_GlobalTheory_ZJ_comp_toSpec__eq_11e8071af3dc
-- name    : P2M_GlobalTheory_ZJ_comp_toSpec__eq_11e8071af3dc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:36.932966+00:00
-- url     : https://prove2.me/theorems/df23ddfb-d044-5d86-9b1c-1b5c201eaec0
-- title:
--   P2 M Global Theory ZJ comp to Spec  eq 11e8071af3dc: P2 M Global Theory ZJ comp to Spec  eq 11e8071af3dc
-- statement:
--   The P2 M Global Theory ZJ comp to Spec  eq 11e8071af3dc construction uses the P2 M Global Theory ZJ comp to Spec  eq 11e8071af3dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L125-L128

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ

theorem P2M_GlobalTheory_ZJ_comp_toSpec__eq_11e8071af3dc {X : Scheme.{0}} (W : X.Opens) {L : CommRingCat.{0}} (m : Spec L ⟶ W.toScheme) :
    m ≫ W.toSpecΓ = Spec.map (ptVal W m) := by sorry

alias «GlobalTheory».«ZJ».«comp_toSpecΓ_eq» := P2M_GlobalTheory_ZJ_comp_toSpec__eq_11e8071af3dc
