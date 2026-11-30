-- Prove2me | Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
-- name    : P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:56:30.746072+00:00
-- url     : https://prove2.me/theorems/fa9958ad-f22d-4936-b765-c1565cb93c01
-- title:
--   P2 M Formalism Main Notions Aux Block8 Pf w   le 5b39ce64b586: P2 M Formalism Main Notions Aux Block8 Pf w   le 5b39ce64b586
-- statement:
--   The P2 M Formalism Main Notions Aux Block8 Pf w   le 5b39ce64b586 construction uses the P2 M Formalism Main Notions Aux Block8 Pf w   le 5b39ce64b586 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean#L81-L87

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586 (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.b' / s.x ∧ s.b' / s.x ≤ s.b' := by sorry

alias «Formalism».«MainNotions».«AuxBlock8».«Pf».«w''_le» := P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
