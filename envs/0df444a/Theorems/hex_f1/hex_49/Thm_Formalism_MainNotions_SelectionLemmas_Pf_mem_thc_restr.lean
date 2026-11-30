-- Prove2me | Theorems.hex_f1.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_thc_restr
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.mem_thc_restr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:46:55.629978+00:00
-- url     : https://prove2.me/theorems/f14939af-cd4e-5cc0-b5ad-da8b55a1b7d7
-- title:
--   Pf: mem thc restr
-- statement:
--   The Pf construction uses the mem thc restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L98-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscPowerMonomialMemSupported.lean#L98-L107

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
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
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.mem_thc_restr (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ) (x : ℤ) (hx : x ∈ X.toLate j) :
    X.thc p K j (X.restr j b) x = X.thc p K j b x := by sorry
