-- Prove2me | Theorems.hex_e1.hex_f5.Thm_GlobalTheory_CMVal_Euler_shift_coord
-- name    : GlobalTheory.CMVal.Euler.shift_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T13:19:13.928921+00:00
-- url     : https://prove2.me/theorems/e1f54534-a6ac-4cd5-a5e5-d853cfcc43c5
-- title:
--   Euler: shift coord
-- statement:
--   The Euler construction uses the shift coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForallLocInShift.lean#L198-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForallLocInShift.lean#L198-L200

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.Euler.shift_coord {π : (Af E)ˣ} (y : (Af E)ˣ) {w : HeightOneSpectrum (𝓞 E)} (h : (π : Af E) w = 1) :
    ((π⁻¹ * y : (Af E)ˣ) : Af E) w = (y : Af E) w := by sorry
