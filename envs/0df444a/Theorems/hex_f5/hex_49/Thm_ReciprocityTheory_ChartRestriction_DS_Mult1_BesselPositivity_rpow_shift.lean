-- Prove2me | Theorems.hex_f5.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_rpow_shift
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.rpow_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:49:35.132828+00:00
-- url     : https://prove2.me/theorems/f549fcc2-61c4-58b7-8210-5a8084ec3f82
-- title:
--   Bessel Positivity: rpow shift
-- statement:
--   The Bessel Positivity construction uses the rpow shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L28-L39

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.rpow_shift (hGL : GNLower) {x t : Mat k r} (hx : x ∈ GV k r) (ht : t ∈ GV k r) {e : ℝ} (he : 0 ≤ e) :
    gN (x * t) ^ (-e) ≤ (cc k r * gN x) ^ e * gN t ^ (-e) := by sorry
