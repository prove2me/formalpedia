-- Prove2me | Theorems.hex_ff.hex_64.Thm_GlobalTheory_T_primitiveBalancedForm_eq_of_same_ray
-- name    : GlobalTheory.T.primitiveBalancedForm_eq_of_same_ray
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:17:23.857395+00:00
-- url     : https://prove2.me/theorems/ff6433a4-b2f6-5f1b-a00b-8c45c332aab5
-- title:
--   T: primitive Balanced Form eq of same ray
-- statement:
--   The T construction uses the primitive Balanced Form eq of same ray property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveBalancedFormEqOfSameRayStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveBalancedFormEqOfSameRayStatement.lean#L7-L9

import Mathlib
import Definitions.hex_43.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveBalancedFormEqOfSameRay
import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_89.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveBalancedFormEqOfSameRayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primitiveBalancedForm_eq_of_same_ray : ∀ {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X]
    (β β' : balForms bar X) (p r : ℕ), IsPrim bar β → IsPrim bar β' → 0 < p → 0 < r → p • β = r • β' → β = β' := by sorry
