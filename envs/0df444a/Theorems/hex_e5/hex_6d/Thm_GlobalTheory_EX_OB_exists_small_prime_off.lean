-- Prove2me | Theorems.hex_e5.hex_6d.Thm_GlobalTheory_EX_OB_exists_small_prime_off
-- name    : GlobalTheory.EX.OB.exists_small_prime_off
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:56:38.996569+00:00
-- url     : https://prove2.me/theorems/e56da5f8-bd47-5df7-b36f-93d146e790ea
-- title:
--   OB: exists small prime off
-- statement:
--   The OB construction uses the exists small prime off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSmallPrimeOff.lean#L25-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSmallPrimeOff.lean#L25-L67

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHcParamOfCode
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_87.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSmallPrimeOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.OB

theorem GlobalTheory.EX.OB.exists_small_prime_off (h : SmallPrimeOne) (C8 : ℝ) (h8 : 1 ≤ C8) : ∃ C9 : ℝ, 1 ≤ C9 ∧ ∀ N p p' : ℕ, 2 ≤ N →
    p.Prime → p'.Prime → (p : ℝ) ≤ (N : ℝ) ^ C8 → (p' : ℝ) ≤ (N : ℝ) ^ C8 →
    ∃ q1 : ℕ, q1.Prime ∧ q1 % N = 1 ∧ q1 ≠ p ∧ q1 ≠ p' ∧ q1 % (leastOff (N * (p - 1) * (p' - 1)) * N) = 1 ∧
      (q1 : ℝ) ≤ (N : ℝ) ^ C9 := by sorry
