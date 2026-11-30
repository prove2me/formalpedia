-- Prove2me | Theorems.hex_e8.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_cont_sig_sy
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.cont_sig_sy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:08.324836+00:00
-- url     : https://prove2.me/theorems/e892d951-05d8-5204-8258-826b93799e80
-- title:
--   Reproducing Formula: cont sig sy
-- statement:
--   The Reproducing Formula construction uses the cont sig sy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L112-L119

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.cont_sig_sy (X : SigData k r) (z : Fin (2 * r + k + 1) → ℂ) (hCG : IsClosedSubgroup (GV k r)) (x : X.Hs) :
    ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) =>
      X.σ (Matrix.of q.2.2 * Matrix.of q.2.1 * Matrix.of q.1) x) (EE k r z) := by sorry
