-- Prove2me | Theorems.hex_dd.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_meas
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.gv_meas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:01:39.909272+00:00
-- url     : https://prove2.me/theorems/dd2d0e7f-f99f-46c4-a94e-83fe8c58b426
-- title:
--   Smooth A: gv meas
-- statement:
--   The Smooth A construction uses the gv meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L255-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L255-L256

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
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
variable {μ : Measure (Mt k r)}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.gv_meas : MeasurableSet (α := Mt k r) (GV k r) := by sorry
