-- Prove2me | Theorems.hex_ee.hex_3c.Thm_UpperTheory_baseChange_curve_functionField_comp_of_normal
-- name    : UpperTheory.baseChange_curve_functionField_comp_of_normal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:44:41.073847+00:00
-- url     : https://prove2.me/theorems/ee3cd002-572f-54ff-a1d3-b63bfd3936b1
-- title:
--   Upper Theory: base Change curve function Field comp of normal
-- statement:
--   The Upper Theory construction uses the base Change curve function Field comp of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BaseChangeCurveFunctionFieldCompOfNormal.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BaseChangeCurveFunctionFieldCompOfNormal.lean#L106-L108

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9d.hex_01.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsH1MuOfLocallyUnitTimesPower
import Definitions.hex_f5.hex_71.Def_Development_EtaleCohomology_KummerTheory_FinAlgExt
import Definitions.hex_fb.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsUnitKummerEqOfPicardTorsionFree
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_a6.hex_11.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsRootOfKummerClassEqZero
import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BaseChangeCurveFunctionFieldCompOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct

theorem UpperTheory.baseChange_curve_functionField_comp_of_normal :
    Hyps → ∀ (q : ℕ) [NeZero q] (k L : Type) [Field k] [IsAlgClosed k] [Field L] [IsAlgClosed L] [Algebra k L], IsUnit (q : k) → ∀ {C : Scheme.{0}} [IsIntegral C] (c : C ⟶ Sp k), IsCurve c → ∀ {X : Scheme.{0}} [IsIntegral X] (u : X ⟶ C) (x : X ⟶ Sp L), IsPullback u x c (Spec.map (CommRingCat.ofHom (algebraMap k L))) → (∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y)) → ∀ φ : C.functionField →+* X.functionField, Spec.map (CommRingCat.ofHom φ) ≫ (C.fromSpecStalk (genericPoint C)) = (X.fromSpecStalk (genericPoint X)) ≫ u → ∀ F : (X.functionField)ˣ, (∀ y : X, ∃ (u : (X.presheaf.stalk y)ˣ) (h : (X.functionField)ˣ), (F : X.functionField) = algebraMap (X.presheaf.stalk y) X.functionField u * (h : X.functionField) ^ q) → ∃ (f : (C.functionField)ˣ) (h : (X.functionField)ˣ), (F : X.functionField) = φ f * (h : X.functionField) ^ q := by sorry
