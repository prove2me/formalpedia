-- Prove2me | Theorems.hex_f7.hex_91.Thm_GlobalTheory_NormSurjMod_exists_mul_bar_sub_eq_nsmul
-- name    : GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:58:55.404983+00:00
-- url     : https://prove2.me/theorems/f791f50e-394c-5603-864d-3212d1cb95ca
-- title:
--   Norm Surj Mod: exists mul bar sub eq nsmul
-- statement:
--   The Norm Surj Mod construction uses the exists mul bar sub eq nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L123-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L123-L152

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.NormSurjMod.exists_mul_bar_sub_eq_nsmul : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ),
    0 < N → ∀ u : 𝓞 E, (∃ b : 𝓞 E, H.bar u - u = N • b) → (∃ v b : 𝓞 E, u * v - 1 = N • b) →
      ∃ x b : 𝓞 E, x * H.bar x - u = N • b := by sorry
