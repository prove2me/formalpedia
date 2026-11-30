-- Prove2me | Theorems.hex_ee.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_rd_bounds
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.rd_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:35:17.356855+00:00
-- url     : https://prove2.me/theorems/ee574683-83c1-587a-a218-40796d6b2c8e
-- title:
--   Curve Continuity: rd bounds
-- statement:
--   The Curve Continuity construction uses the rd bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L172-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L172-L205

import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.rd_bounds {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) (F : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) :
    ‖Formalism.REAL.Rd (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) F g‖ ≤
              (‖Formalism.REAL.Eab ε a b F g‖ + ‖Formalism.REAL.Eab ε b a F g‖) / 2 ∧
      ‖Formalism.REAL.Rd (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) F g‖ ≤
        (‖Formalism.REAL.Eab ε a b F g‖ + ‖Formalism.REAL.Eab ε b a F g‖) / 2 := by sorry
