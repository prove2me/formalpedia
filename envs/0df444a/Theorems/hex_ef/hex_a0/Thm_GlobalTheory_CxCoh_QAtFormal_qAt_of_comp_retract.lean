-- Prove2me | Theorems.hex_ef.hex_a0.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_of_comp_retract
-- name    : GlobalTheory.CxCoh.QAtFormal.qAt_of_comp_retract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:26:12.52832+00:00
-- url     : https://prove2.me/theorems/efa04447-d5e2-586b-a988-7e83c0c1a97c
-- title:
--   QAt Formal: q At of comp retract
-- statement:
--   The QAt Formal construction uses the q At of comp retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexQuasiIsoAtFormalProperties.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexQuasiIsoAtFormalProperties.lean#L50-L76

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.QAtFormal
universe u
variable {C : Type u} [Category.{0} C] (K : Cx C)

theorem GlobalTheory.CxCoh.QAtFormal.qAt_of_comp_retract {T T' T'' : C} (a : T ⟶ T') (b : T' ⟶ T'') (c : T'' ⟶ T')
    (hbc : b ≫ c = 𝟙 T') (h : K.QAt (a ≫ b)) : K.QAt a := by sorry
