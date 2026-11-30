-- Prove2me | Theorems.hex_e0.hex_cc.Thm_GroundTheory_Arith_Abelian_one_le_v_iff
-- name    : GroundTheory.Arith.Abelian.one_le_v_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:36.957686+00:00
-- url     : https://prove2.me/theorems/e0cc69ee-6d0b-47b5-b9be-ca7946e83f6d
-- title:
--   Abelian: one le v iff
-- statement:
--   The Abelian construction uses the one le v iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L310-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L310-L311

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
include hπ

theorem GroundTheory.Arith.Abelian.one_le_v_iff {a : 𝒪} : 1 ≤ v a ↔ π ∣ a := by sorry
