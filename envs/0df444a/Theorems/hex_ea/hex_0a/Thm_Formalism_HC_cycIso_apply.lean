-- Prove2me | Theorems.hex_ea.hex_0a.Thm_Formalism_HC_cycIso_apply
-- name    : Formalism.HC.cycIso_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T16:55:27.414959+00:00
-- url     : https://prove2.me/theorems/ea0adc84-ae44-4eae-9fc4-4d073c204703
-- title:
--   HC: cyc Iso apply
-- statement:
--   The HC construction uses the cyc Iso apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameCyclicGenerator.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/FrameCyclicGenerator.lean#L83-L88

import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_bf.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameCyclicGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition

theorem Formalism.HC.cycIso_apply (e : ℕ) (i : ZMod (2 ^ e)) :
    cycIso e (Multiplicative.ofAdd i) = hcl e (u5 (e + 2)) ^ i.val := by sorry
