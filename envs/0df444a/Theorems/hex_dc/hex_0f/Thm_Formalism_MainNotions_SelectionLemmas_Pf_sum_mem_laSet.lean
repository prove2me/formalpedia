-- Prove2me | Theorems.hex_dc.hex_0f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_mem_laSet
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_mem_laSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:20.003741+00:00
-- url     : https://prove2.me/theorems/dc0f6b35-0535-42f0-95e1-6680e52d9224
-- title:
--   Pf: sum mem la Set
-- statement:
--   The Pf construction uses the sum mem la Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumMemLaSet.lean#L20-L32

import Definitions.hex_5a.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FamilyDegreesAdmissible
import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_mem_laSet (F : SumFacts X p K) {j0 x0 : ℤ} (hx0 : x0 ∈ X.toLate j0) (v : Fin (r + K) → ℕ)
    (h1 : ∀ c, v c < X.Pz p K j0 x0) (h2 : ∑ c, v c ≤ X.a' p K (posOf n' x0))
    (h3 : (∑ c, v c) % X.Pz p K j0 x0 = X.a' p K (posOf n' x0) % X.Pz p K j0 x0) :
    v ∈ X.laSet p K (posOf n' x0) := by sorry
