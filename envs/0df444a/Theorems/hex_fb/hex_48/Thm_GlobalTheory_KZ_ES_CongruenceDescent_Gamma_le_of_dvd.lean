-- Prove2me | Theorems.hex_fb.hex_48.Thm_GlobalTheory_KZ_ES_CongruenceDescent_Gamma_le_of_dvd
-- name    : GlobalTheory.KZ.ES.CongruenceDescent.Gamma_le_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:32.806387+00:00
-- url     : https://prove2.me/theorems/fb48d008-3e34-450a-aa25-f6ce56ba0e13
-- title:
--   Congruence Descent: Gamma le of dvd
-- statement:
--   The Congruence Descent construction uses the Gamma le of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelMulPowOfInvariantModPow.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelMulPowOfInvariantModPow.lean#L28-L32

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.CongruenceDescent

theorem GlobalTheory.KZ.ES.CongruenceDescent.Gamma_le_of_dvd {N M : ℕ} (h : N ∣ M) : CongruenceSubgroup.Gamma M ≤ CongruenceSubgroup.Gamma N := by sorry
