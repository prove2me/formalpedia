-- Prove2me | Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CMVal_LUnit_intAt_mul
-- name    : GlobalTheory.CMVal.LUnit.intAt_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:35:53.173941+00:00
-- url     : https://prove2.me/theorems/fd8be3a3-0b21-55ac-8191-f46c81fcd49e
-- title:
--   LUnit: int At mul
-- statement:
--   The LUnit construction uses the int At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValCoordOfMemHatOUnits.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValCoordOfMemHatOUnits.lean#L14-L19

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LUnit

theorem GlobalTheory.CMVal.LUnit.intAt_mul {l : ℕ} {a b : ℂ} (ha : IntAt l a) (hb : IntAt l b) : IntAt l (a * b) := by sorry
