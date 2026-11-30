-- Prove2me | Theorems.hex_e1.hex_c4.Thm_UpperTheory_V_FW_pOdd
-- name    : UpperTheory.V.FW.pOdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:16.014737+00:00
-- url     : https://prove2.me/theorems/e1c4bf09-15c2-4e07-9919-ed6360b4a256
-- title:
--   FW: p Odd
-- statement:
--   The FW construction uses the p Odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/POddRelIndexLe.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/POddRelIndexLe.lean#L30-L51

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_74.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_POddRelIndexLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.FW

theorem UpperTheory.V.FW.pOdd :
    ∀ (l : ℕ) (C : Type) [CommGroup C] [Finite C] (J : C →* C), Odd l → (powR C l ⊔ difR J).index ≤ l * Nat.card (minK J ⊓ torK C l : Subgroup C) → (powR C l).index ≤ l * Nat.card (difR J ⊓ torK C l : Subgroup C) ^ 2 := by sorry
