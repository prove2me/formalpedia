-- Prove2me | Theorems.hex_dd.hex_7b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_plHyp_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.plHyp_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:15:12.982363+00:00
-- url     : https://prove2.me/theorems/dd7bd69d-5651-5a72-a482-392e993fa4a1
-- title:
--   Pf: pl Hyp of
-- statement:
--   The Pf construction uses the pl Hyp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeS.lean#L136-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DplusLeBeS.lean#L136-L213

import Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
import Definitions.hex_07.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ)

theorem Formalism.MainNotions.SelectionLemmas.Pf.plHyp_of (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ) (μ : Fin (segN X.F j + 1) → Fin (r + K) → ℤ)
    (dd : Fin (segN X.F j) → ℕ) (hP : X.IsPATH p K j b μ dd) :
    PlHyp (segN X.F j - r) (X.beS p K j b : ℤ) (plPart μ) := by sorry
