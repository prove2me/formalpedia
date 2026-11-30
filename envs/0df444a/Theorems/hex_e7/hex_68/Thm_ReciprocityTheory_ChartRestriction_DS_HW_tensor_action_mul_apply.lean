-- Prove2me | Theorems.hex_e7.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_mul_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:29:48.512153+00:00
-- url     : https://prove2.me/theorems/e7685c9e-3bae-5f98-b829-4a711f816b5a
-- title:
--   HW: tensor action mul apply
-- statement:
--   The HW construction uses the tensor action mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L103-L110

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_mul_apply (A : Fin n → Fin n → Module.End ℂ V) (D : Fin n → Fin n → Matrix ι ι ℂ)
    (a b c d : Fin n) (x : PiLp 2 (fun _ : ι => V)) (i : ι) :
    tensAct A D a b (tensAct A D c d x) i = A a b (A c d (x i)) + ∑ j, D c d i j • A a b (x j) +
      (∑ j, D a b i j • A c d (x j) + ∑ k, (D a b * D c d) i k • x k) := by sorry
