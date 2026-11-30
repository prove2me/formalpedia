-- Prove2me | Theorems.hex_f7.hex_1a.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_weight_factor_ne_zero
-- name    : PositivityTheory.Rg.Sw.AbsSt.Far.weight_factor_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:02:27.229598+00:00
-- url     : https://prove2.me/theorems/f71a478d-d3c8-54f0-bf81-39bdeab57526
-- title:
--   Far: weight factor ne zero
-- statement:
--   The Far construction uses the weight factor ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousSecondCayleyBlockMap.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousSecondCayleyBlockMap.lean#L79-L81

import Mathlib
import Definitions.hex_36.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightAlt
import Definitions.hex_ee.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Far
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.Far.weight_factor_ne_zero (hD : CayleyBlocksInvertible) (p q : ℕ) (e : ℤ) (g : GR n) : F0 p q e g ≠ 0 := by sorry
