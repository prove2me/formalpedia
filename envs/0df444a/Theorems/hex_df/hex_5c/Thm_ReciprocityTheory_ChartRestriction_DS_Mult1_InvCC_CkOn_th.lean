-- Prove2me | Theorems.hex_df.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_CkOn_th
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_th
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:51:55.938438+00:00
-- url     : https://prove2.me/theorems/df5c8869-54dc-59e9-8d73-36db8cefce62
-- title:
--   Inv CC: Ck On th
-- statement:
--   The Inv CC construction uses the Ck On th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L290-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L290-L303

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det) (hEG : embWb k r γ ∈ GV k r)
include hE hEG

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_th {m : ℕ} {F : Mat k r → ℂ} (hF : CkOn (m : ℕ∞) (GV k r) F) :
    CkOn (m : ℕ∞) (GV k r) (F ∘ th k r γ) := by sorry
