-- Prove2me | Theorems.hex_ff.hex_c5.Thm_GlobalTheory_KA_TameUnr_red_self
-- name    : GlobalTheory.KA.TameUnr.red_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:11:00.278869+00:00
-- url     : https://prove2.me/theorems/ffc54b50-d38a-5a67-b5bb-0e181cb422c2
-- title:
--   Tame Unr: red self
-- statement:
--   The Tame Unr construction uses the red self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L128-L129

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Definitions.hex_17.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameShapiroSystemLimitUnramifiedAwayFromL
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameUnr
open GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.TameUnr.red_self (l a : ℕ) (x : (ZMod (l ^ a))ˣ) : red l (le_refl a) x = x := by sorry
