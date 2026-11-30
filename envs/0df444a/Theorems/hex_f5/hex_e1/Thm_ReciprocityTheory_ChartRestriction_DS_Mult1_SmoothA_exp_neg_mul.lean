-- Prove2me | Theorems.hex_f5.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_neg_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_neg_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:49:58.924393+00:00
-- url     : https://prove2.me/theorems/f5e1a39e-67fe-5249-af39-215ed21b5982
-- title:
--   Smooth A: exp neg mul
-- statement:
--   The Smooth A construction uses the exp neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L240-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L240-L244

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_neg_mul (Y : Mat k r) (t : ℝ) (y : Mat k r) :
    NormedSpace.exp ((-t) • Y) * (NormedSpace.exp (t • Y) * y) = y := by sorry
