-- Prove2me | Theorems.hex_e7.hex_73.Thm_GlobalTheory_TraceOrth_comp_pt
-- name    : GlobalTheory.TraceOrth.comp_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:44:50.619406+00:00
-- url     : https://prove2.me/theorems/e7734644-d06b-5854-846d-1927c30e47f6
-- title:
--   Trace Orth: comp pt
-- statement:
--   The Trace Orth construction uses the comp pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean#L176-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean#L176-L181

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {Y : Scheme.{0}} {x x' : Y ⟶ S}
variable {Z : Scheme.{0}} {y : Z ⟶ S} (t : Z ⟶ Y) (h : t ≫ x = y)
omit [GrpObj A]

theorem GlobalTheory.TraceOrth.comp_pt {Z' : Scheme.{0}} {y' : Z' ⟶ S} (u : Z' ⟶ Z) (hu : u ≫ y = y') {t' : Z' ⟶ Y} (ht : u ≫ t = t')
    (h' : t' ≫ x = y') (a : Over.mk y ⟶ A) :
    u ≫ pt t h a = pt t' h' ((Over.homMk u hu : Over.mk y' ⟶ Over.mk y) ≫ a) := by sorry
