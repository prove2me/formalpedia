-- Prove2me | Theorems.hex_f3.hex_4a.Thm_Formalism_MainNotions_PlaneGram_kap_ge_card
-- name    : Formalism.MainNotions.PlaneGram.kap_ge_card
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:45:19.451641+00:00
-- url     : https://prove2.me/theorems/f34a4acd-79d5-4d47-b0eb-21f0bc75c7bf
-- title:
--   Plane Gram: kap ge card
-- statement:
--   The Plane Gram construction uses the kap ge card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/CgeZeroIffIntegral.lean#L425-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/CgeZeroIffIntegral.lean#L425-L426

import Definitions.hex_15.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MemPolKIff
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.PlaneGram.kap_ge_card {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : 1 ≤ r) {L : Type} [Fintype L] (d : L → ℕ) :
    (Fintype.card L : ℝ) * r ≤ kap p r d := by sorry
