-- Prove2me | Theorems.hex_e4.hex_ff.Thm_UpperTheory_Reformulated_B_SpecPointFactorsThroughNumberField_main
-- name    : UpperTheory.Reformulated.B.SpecPointFactorsThroughNumberField.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:02.806906+00:00
-- url     : https://prove2.me/theorems/e4ff9271-50ea-47e6-8223-7ee8a191a130
-- title:
--   Spec Point Factors Through Number Field: main
-- statement:
--   The Spec Point Factors Through Number Field construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteSubfieldSpecial.lean#L32-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteSubfieldSpecial.lean#L32-L66

import Mathlib
import Definitions.hex_86.hex_27.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteSubfieldSpecial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

theorem UpperTheory.Reformulated.B.SpecPointFactorsThroughNumberField.main :
    ∀ (C : Type) [inst : Field C] [inst_1 : CharZero C] [Algebra.IsAlgebraic ℚ C] (X : AlgebraicGeometry.Scheme)
      (π : X ⟶ UpperTheory.Reformulated.B.SpecPointFactorsThroughNumberField.Sp ℤ) [AlgebraicGeometry.LocallyOfFiniteType π] (x : UpperTheory.Reformulated.B.SpecPointFactorsThroughNumberField.Sp C ⟶ X),
      ∃ (K : Type) (x_1 : Field K) (_ : NumberField K) (e : K →+* C) (x' : UpperTheory.Reformulated.B.SpecPointFactorsThroughNumberField.Sp K ⟶ X),
        CategoryTheory.CategoryStruct.comp (UpperTheory.Reformulated.B.SpecPointFactorsThroughNumberField.spMap e) x' = x := by sorry
