-- Prove2me | Theorems.hex_ea.hex_af.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_mul_le__f00533d1c0f5
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_mul_le__f00533d1c0f5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:27.526847+00:00
-- url     : https://prove2.me/theorems/eaaf30ed-c67b-524b-aaac-6ddad8bb8934
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N mul le  f00533d1c0f5: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N mul le  f00533d1c0f5
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N mul le  f00533d1c0f5 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N mul le  f00533d1c0f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/IntSOfSIntFin.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/IntSOfSIntFin.lean#L23-L26

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_mul_le__f00533d1c0f5 {k r : ℕ} (A B : Mat k r) :
    Formalism.FourierDecayAlt.B.gN (A * B) ≤ Formalism.FourierDecayAlt.B.gN A * Formalism.FourierDecayAlt.B.gN B := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«IntS».«gN_mul_le'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_mul_le__f00533d1c0f5
