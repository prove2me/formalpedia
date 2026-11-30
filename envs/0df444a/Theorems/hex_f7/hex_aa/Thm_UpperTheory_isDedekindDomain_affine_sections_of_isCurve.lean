-- Prove2me | Theorems.hex_f7.hex_aa.Thm_UpperTheory_isDedekindDomain_affine_sections_of_isCurve
-- name    : UpperTheory.isDedekindDomain_affine_sections_of_isCurve
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:08.154948+00:00
-- url     : https://prove2.me/theorems/f7aa3689-3403-5744-9fcc-7e6dc2cd9f6b
-- title:
--   Upper Theory: is Dedekind Domain affine sections of is Curve
-- statement:
--   The Upper Theory construction uses the is Dedekind Domain affine sections of is Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsDedekindDomainAffineSectionsOfIsCurve.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsDedekindDomainAffineSectionsOfIsCurve.lean#L28-L33

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsDedekindDomainAffineSectionsOfIsCurve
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

theorem UpperTheory.isDedekindDomain_affine_sections_of_isCurve :
    ∀ (k : Type) [Field k] [IsAlgClosed k] {C : Scheme.{0}} (c : C ⟶ Sp k), IsCurve c → (∀ W : C.Opens, IsAffineOpen W → (W : Set C).Nonempty → IsDedekindDomain Γ(C, W) ∧ ¬ IsField Γ(C, W)) ∧ ∀ y : C, IsIntegrallyClosed (C.presheaf.stalk y) := by sorry
