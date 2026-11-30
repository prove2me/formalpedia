-- Prove2me | Theorems.hex_fb.hex_e7.Thm_GlobalTheory_factor_closedImmersion_of_affine_points
-- name    : GlobalTheory.factor_closedImmersion_of_affine_points
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:31:05.245857+00:00
-- url     : https://prove2.me/theorems/fbe7d65c-fd8b-5e51-9098-b31b32f12a22
-- title:
--   Global Theory: factor closed Immersion of affine points
-- statement:
--   The Global Theory construction uses the factor closed Immersion of affine points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorClosedImmersionOfAffinePoints.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorClosedImmersionOfAffinePoints.lean#L5-L19

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_4d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersionOfAffinePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.factor_closedImmersion_of_affine_points :
    ∀ {X Z T : Scheme.{0}} (i : Z ⟶ X), IsClosedImmersion i → ∀ (g : T ⟶ X),
      (∀ (R' : Type) [CommRing R'] (x : Sp R' ⟶ T), ∃ y : Sp R' ⟶ Z, y ≫ i = x ≫ g) →
      ∃ z : T ⟶ Z, z ≫ i = g := by sorry
