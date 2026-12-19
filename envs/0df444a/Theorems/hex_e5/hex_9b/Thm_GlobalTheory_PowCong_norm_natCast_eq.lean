-- Prove2me | Theorems.hex_e5.hex_9b.Thm_GlobalTheory_PowCong_norm_natCast_eq
-- name    : GlobalTheory.PowCong.norm_natCast_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:16:52.085981+00:00
-- url     : https://prove2.me/theorems/e59ba356-f291-54a9-8345-170f1bb29649
-- title:
--   Pow Cong: norm nat Cast eq
-- statement:
--   The Pow Cong construction uses the norm nat Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormIntCastLeOfDvd.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormIntCastLeOfDvd.lean#L16-L18

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_50.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormIntCastLeOfDvd
import Theorems.hex_db.hex_27.Thm_Formalism_LT_ExpP_norm_natCast_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.PowCong
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PowCong.norm_natCast_eq (n : ℕ) : ‖(n : Qbar l)‖ = ‖(n : ℚ_[l])‖ := by sorry
