-- Prove2me | Theorems.hex_e5.hex_59.Thm_Formalism_MainNotions_SelectionLemmas_Pf_first_sum_factor_bounds
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.first_sum_factor_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:43:52.870024+00:00
-- url     : https://prove2.me/theorems/e559c109-d83e-56e1-9658-a2ec97c35576
-- title:
--   Pf: first sum factor bounds
-- statement:
--   The Pf construction uses the first sum factor bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L139-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FamilyDegreesAdmissible.lean#L139-L150

import Definitions.hex_ce.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FactorialMulChooseEqProdRange
import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.first_sum_factor_bounds (hY : 1 ≤ X.Y) (ha : 32 * X.Y ≤ X.a) (hNs : 1 ≤ X.Ns) :
    1 - 1 / (32 * X.Y) ≤ X.firstSumFactor ∧ 0 ≤ X.firstSumFactor := by sorry
