-- Prove2me | Theorems.hex_f0.hex_e3.Thm_PositivityTheory_HtPt_Twpair_mem_maximalIdeal_iff
-- name    : PositivityTheory.HtPt.Twpair.mem_maximalIdeal_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:32:21.242926+00:00
-- url     : https://prove2.me/theorems/f0e3f671-647b-582d-882e-58192db80c20
-- title:
--   Twpair: mem maximal Ideal iff
-- statement:
--   The Twpair construction uses the mem maximal Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L155-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L155-L158

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]

theorem PositivityTheory.HtPt.Twpair.mem_maximalIdeal_iff [IsLocalRing O] (hv : v.Integers O) (x : O) :
    x ∈ IsLocalRing.maximalIdeal O ↔ v (algebraMap O C x) < 1 := by sorry
