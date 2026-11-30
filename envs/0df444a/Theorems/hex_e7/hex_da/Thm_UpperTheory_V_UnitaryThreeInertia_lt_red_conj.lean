-- Prove2me | Theorems.hex_e7.hex_da.Thm_UpperTheory_V_UnitaryThreeInertia_lt_red_conj
-- name    : UpperTheory.V.UnitaryThreeInertia.lt_red_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:27.266403+00:00
-- url     : https://prove2.me/theorems/e7dab9ae-8009-57c7-91e9-4f787eb3d2fc
-- title:
--   Unitary Three Inertia: lt red conj
-- statement:
--   The Unitary Three Inertia construction uses the lt red conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtRedConj.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LtRedConj.lean#L42-L63

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_e6.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtRedConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.lt_red_conj :
    ∀ {O R D : Type} [CommRing O] [IsLocalRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [Group D] [TopologicalSpace D] (η : D →* ℤˣ) (Ψ : D →* Oˣ) (r : D →* GG 3 R) (h : GL (Fin 3) R),
      InHat h → Red η Ψ r → InHat h⁻¹ ∧ Red η Ψ (conjBy h r) ∧ (IsLocallyConstant η → IsLocallyConstant (mats r) → IsLocallyConstant (mats (conjBy h r))) := by sorry
