-- Prove2me | Theorems.hex_dc.hex_19.Thm_GlobalTheory_PowCong_norm_natCast_eq_one
-- name    : GlobalTheory.PowCong.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:06:51.141452+00:00
-- url     : https://prove2.me/theorems/dc1930d4-ac40-51b9-abb4-639757fb94db
-- title:
--   Pow Cong: norm nat Cast eq one
-- statement:
--   The Pow Cong construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormIntCastLeOfDvd.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormIntCastLeOfDvd.lean#L27-L29

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_50.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormIntCastLeOfDvd
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_HeckeVal_norm_natCast_eq_one
import Theorems.hex_61.hex_ba.Thm_GlobalTheory_LocalData_norm_natCast_eq_one
import Theorems.hex_61.hex_43.Thm_P2M_PI_PolydiscIntegrality__norm_natCast_eq_one_3f360323e265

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

theorem GlobalTheory.PowCong.norm_natCast_eq_one {n : ℕ} (h : ¬ l ∣ n) : ‖(n : Qbar l)‖ = 1 := by sorry
