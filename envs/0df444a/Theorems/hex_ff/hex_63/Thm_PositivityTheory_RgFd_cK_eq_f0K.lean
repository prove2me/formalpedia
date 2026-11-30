-- Prove2me | Theorems.hex_ff.hex_63.Thm_PositivityTheory_RgFd_cK_eq_f0K
-- name    : PositivityTheory.RgFd.cK_eq_f0K
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:00.760898+00:00
-- url     : https://prove2.me/theorems/ff6304ec-ade4-59d3-8f6f-1f13b8aca23b
-- title:
--   Rg Fd: c K eq f0 K
-- statement:
--   The Rg Fd construction uses the c K eq f0 K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/ModelFunctionsMultiply.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/FormalDegreeFormula/ModelFunctionsMultiply.lean#L35-L41

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_62.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}

theorem PositivityTheory.RgFd.cK_eq_f0K (hM : CkModel) (hT : CkTwist) {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ)
    (m : Fin n → ℤ) (hm : NonnegDom ε m) (c : ℤ) (hΛ : ∀ a, Λ a = (m a : ℝ) + c) (k : KG ε) :
    cK T k = ‖f0K ε m k‖ := by sorry
