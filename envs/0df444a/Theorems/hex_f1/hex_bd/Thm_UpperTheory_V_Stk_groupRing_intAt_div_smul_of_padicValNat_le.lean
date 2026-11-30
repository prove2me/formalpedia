-- Prove2me | Theorems.hex_f1.hex_bd.Thm_UpperTheory_V_Stk_groupRing_intAt_div_smul_of_padicValNat_le
-- name    : UpperTheory.V.Stk.groupRing_intAt_div_smul_of_padicValNat_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:21:40.510147+00:00
-- url     : https://prove2.me/theorems/f1bd50de-860d-4571-b557-3d16ef38f321
-- title:
--   Stk: group Ring int At div smul of padic Val Nat le
-- statement:
--   The Stk construction uses the group Ring int At div smul of padic Val Nat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/GroupRingIntAtDivSmulOfPadicValNatLe.lean#L6-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/GroupRingIntAtDivSmulOfPadicValNatLe.lean#L6-L45

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_65.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_GroupRingIntAtDivSmulOfPadicValNatLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V

theorem UpperTheory.V.Stk.groupRing_intAt_div_smul_of_padicValNat_le :
    ∀ (l : ℕ) [Fact l.Prime] (M D t : ℕ), 0 < M → 0 < D → t + padicValNat l D ≤ padicValNat l M →
      ∀ (Γ : Type) [CommGroup Γ] (z : MonoidAlgebra ℤ Γ), B4.IntAt l t (((M : ℚ) / (D : ℚ)) • Stk.cf ℚ Γ z) := by sorry
