-- Prove2me | Theorems.hex_dc.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_HW_ext1Dual_mulVec_star
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.ext1Dual_mulVec_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:29:55.049231+00:00
-- url     : https://prove2.me/theorems/dc04bfd9-429a-567f-9152-c05b7366f7a5
-- title:
--   HW: ext1 Dual mul Vec star
-- statement:
--   The HW construction uses the ext1 Dual mul Vec star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L86-L90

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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ReciprocityTheory.ChartRestriction.DS.HW.ext1Dual_mulVec_star {G : Fin n → Fin n → Matrix ι ι ℂ} (hGu : ∀ a b, ε a = ε b → G b a = (G a b)ᴴ)
    {a b : Fin n} (hab : ε a = ε b) (f : ι → ℂ) : matrixFamilyDual G a b *ᵥ star f = -star (G b a *ᵥ f) := by sorry
