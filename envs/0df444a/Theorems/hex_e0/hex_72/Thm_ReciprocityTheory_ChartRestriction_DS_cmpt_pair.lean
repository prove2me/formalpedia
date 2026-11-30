-- Prove2me | Theorems.hex_e0.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_pair
-- name    : ReciprocityTheory.ChartRestriction.DS.cmpt_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:30:19.095296+00:00
-- url     : https://prove2.me/theorems/e072dad1-f8ec-52a8-9ea6-9a2de90419c7
-- title:
--   DS: cmpt pair
-- statement:
--   The DS construction uses the cmpt pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/Compact.lean#L172-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/Compact.lean#L172-L189

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_92.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_RhoEqRhoCAddRhoN
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : S7.KType ε Λ)

theorem ReciprocityTheory.ChartRestriction.DS.cmpt_pair (he : ∀ a b, ε a = ε b) {a b : Fin n} (hab : a < b) :
    (casWt (a, b) * casSg ε (a, b)) • (T.dτ (casGen ε (a, b)) * T.dτ (casGen ε (a, b))) +
      (casWt (b, a) * casSg ε (b, a)) • (T.dτ (casGen ε (b, a)) * T.dτ (casGen ε (b, a))) =
    -(T.dτ (single a b 1) * T.dτ (single b a 1) + T.dτ (single b a 1) * T.dτ (single a b 1)) := by sorry
