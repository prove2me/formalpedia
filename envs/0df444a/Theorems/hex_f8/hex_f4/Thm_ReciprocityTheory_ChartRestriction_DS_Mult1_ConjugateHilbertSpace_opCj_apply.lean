-- Prove2me | Theorems.hex_f8.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateHilbertSpace_opCj_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.opCj_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:45:02.147922+00:00
-- url     : https://prove2.me/theorems/f8f4911c-a541-5b26-ac22-13fc65ff2d15
-- title:
--   Conjugate Hilbert Space: op Cj apply
-- statement:
--   The Conjugate Hilbert Space construction uses the op Cj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoA.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoA.lean#L58-L58

import Mathlib
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.opCj_apply (A : H →L[ℂ] H) (x : Cj H) : opCj A x = toCj (A (ofCj x)) := by sorry
