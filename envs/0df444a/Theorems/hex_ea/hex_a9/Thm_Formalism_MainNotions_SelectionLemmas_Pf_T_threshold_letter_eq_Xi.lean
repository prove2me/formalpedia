-- Prove2me | Theorems.hex_ea.hex_a9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_threshold_letter_eq_Xi
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.threshold_letter_eq_Xi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:42:39.616345+00:00
-- url     : https://prove2.me/theorems/eaa995f3-e5e4-527b-ab32-5794ed4a66d6
-- title:
--   T: threshold letter eq Xi
-- statement:
--   The T construction uses the threshold letter eq Xi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypOfTypical.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TypOfTypical.lean#L120-L134

import Definitions.hex_70.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdIccOneEqProdRange
import Definitions.hex_77.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypOfTypical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
open Formalism.InvariantFactorPaths
variable {N r K : ℕ}
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.threshold_letter_eq_Xi (H : HypT N n0 r K LL B od bb a La p) (i : Fin N) :
    (toL r K LL B).XT 13 La (toB bb p) (i.val + 1) = Xi r K bb La p i := by sorry
