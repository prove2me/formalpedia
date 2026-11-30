-- Prove2me | Theorems.hex_de.hex_3e.Thm_Formalism_MainNotions_Pf14_rank_mul_conductor_div_le_one
-- name    : Formalism.MainNotions.Pf14.rank_mul_conductor_div_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:44:53.129104+00:00
-- url     : https://prove2.me/theorems/de3e5701-237b-44b5-b965-a1845129d292
-- title:
--   Pf14: rank mul conductor div le one
-- statement:
--   The Pf14 construction uses the rank mul conductor div le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L109-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RankMulConductorDivLeOne.lean#L109-L134

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_f3.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_NumericProductInequality
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.Pf14.rank_mul_conductor_div_le_one {C : ℝ} (hC : 2 ≤ C) {p n' m r : ℕ} {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {de h x : ℝ}
    {lam0 : Fin n' → Fin (m + 1) → ℤ} {aT bT : Fin n' → ℤ} {a Y : ℝ} {cpp c0 Dp cStar : ℕ}
    (H : Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar) :
    ((m + 1 : ℕ) : ℝ) * c0 / a ≤ 1 := by sorry
