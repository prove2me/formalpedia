-- Prove2me | Theorems.hex_ea.hex_13.Thm_UpperTheory_V_Ws_exists_sign_twist_char_eq_of_charpoly_twist_invariant
-- name    : UpperTheory.V.Ws.exists_sign_twist_char_eq_of_charpoly_twist_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:48.177264+00:00
-- url     : https://prove2.me/theorems/ea13c7fc-bf39-5350-96d4-2d6a44f5c832
-- title:
--   Ws: exists sign twist char eq of charpoly twist invariant
-- statement:
--   The Ws construction uses the exists sign twist char eq of charpoly twist invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsSignTwistCharEqOfCharpolyTwistInvariant.lean#L26-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsSignTwistCharEqOfCharpolyTwistInvariant.lean#L26-L60

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_27.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CharPerm
import Definitions.hex_fa.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_ExistsSignTwistCharEqOfCharpolyTwistInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.exists_sign_twist_char_eq_of_charpoly_twist_invariant :
    ∀ (K k k' B G : Type) [Field K] [Field k] [Field k'] [CommRing B] [Group G] (n : ℕ) (r : G →* Matrix (Fin n) (Fin n) B)
      (j : B →+* K) (φ : B →+* k') (ι : k →+* k') (χ : Fin n → G →* kˣ) (η : G →* ℤˣ), Function.Injective j →
      (∀ g, (r g).charpoly.map φ = ∏ i, (X - C (ι (χ i g)))) →
      (∀ g, ((r g).map j).charpoly = ((((η g : ℤˣ) : ℤ) : K) • (r g).map j).charpoly) →
      ∀ i, ∃ i', W.pushCh (Int.castRingHom k) η * χ i = χ i' := by sorry
