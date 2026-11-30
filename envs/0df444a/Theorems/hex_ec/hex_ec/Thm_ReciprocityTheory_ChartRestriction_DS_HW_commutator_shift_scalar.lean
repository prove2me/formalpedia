-- Prove2me | Theorems.hex_ec.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_HW_commutator_shift_scalar
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.commutator_shift_scalar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:29:38.129512+00:00
-- url     : https://prove2.me/theorems/ececb3c4-37a1-5ddf-b517-eadd01011413
-- title:
--   HW: commutator shift scalar
-- statement:
--   The HW construction uses the commutator shift scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L25-L28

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem ReciprocityTheory.ChartRestriction.DS.HW.commutator_shift_scalar (X Y : Module.End ℂ V) (s r : ℂ) :
    (X + s • 1) * (Y + r • 1) - (Y + r • 1) * (X + s • 1) = X * Y - Y * X := by sorry
