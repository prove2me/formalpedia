-- Prove2me | Theorems.hex_e4.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_conjTranspose
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities.gN_conjTranspose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:45:07.378743+00:00
-- url     : https://prove2.me/theorems/e4cc878d-c722-5ecf-92e7-607823767709
-- title:
--   Conjugate Norm Inequalities: g N conj Transpose
-- statement:
--   The Conjugate Norm Inequalities construction uses the g N conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JPairsA.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JPairsA.lean#L27-L28

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities.gN_conjTranspose {k r : ℕ} (A : Mat k r) : gN Aᴴ = gN A := by sorry
