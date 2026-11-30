-- Prove2me | Theorems.hex_e5.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_lf_dom
-- name    : ReciprocityTheory.ChartRestriction.DS.lf_dom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:01:45.415128+00:00
-- url     : https://prove2.me/theorems/e587cea0-5ce4-545d-89fa-f4a5f198c40d
-- title:
--   DS: lf dom
-- statement:
--   The DS construction uses the lf dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockD.lean#L72-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/LowFockD.lean#L72-L106

import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_46.hex_66.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CarSumSqZeroOfAnti
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.lf_dom {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam) {M : Type*} [AddCommGroup M]
    [Module ℂ M] {F : Fin n → Fin n → Module.End ℂ M} (hF : Formalism.REAL.KRel ε F) {V : Submodule ℂ M}
    (hV : IsKIrrHW ε F (lowK ε lam) V) :
    ∀ a b, a < b → ε a = ε b →
      (lowK ε lam + (rhoHol ε - rhoN ε)) b ≤ (lowK ε lam + (rhoHol ε - rhoN ε)) a := by sorry
