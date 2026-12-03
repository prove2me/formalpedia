-- Prove2me | Theorems.hex_f9.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_coeff_sum_C_mul_X_pow_sub_1fb7dcc0a792
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_coeff_sum_C_mul_X_pow_sub_1fb7dcc0a792
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:46:17.566171+00:00
-- url     : https://prove2.me/theorems/f951964b-7ead-5c2c-bc1c-b4313d864c93
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift coeff sum C mul X pow sub 1fb7dcc0a792: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift coeff sum C mul X po
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift coeff sum C mul X pow sub 1fb7dcc0a792 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift coeff sum C mul X pow sub 1fb7dcc0a792 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L46-L57

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_coeff_sum_C_mul_X_pow_sub_1fb7dcc0a792 {R : Type*} [CommRing R] (n : ℕ) (b : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (b i) * Polynomial.X ^ (n - i)).coeff k =
      if k ≤ n then b (n - k) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«coeff_sum_C_mul_X_pow_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_coeff_sum_C_mul_X_pow_sub_1fb7dcc0a792
