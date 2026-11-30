-- Prove2me | Theorems.hex_eb.hex_73.Thm_PositivityTheory_RgHe3_SquareIdentity_swap_ne
-- name    : PositivityTheory.RgHe3.SquareIdentity.swap_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:29:46.401992+00:00
-- url     : https://prove2.me/theorems/eb73980d-059b-585a-b868-fc7b876b9492
-- title:
--   Square Identity: swap ne
-- statement:
--   The Square Identity construction uses the swap ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/AdjointSignSymmetry/SquareIdentityHolds.lean#L47-L54

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_e3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_AdjointSignSymmetry_SquareIdentityHolds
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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.SquareIdentity
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.SquareIdentity.swap_ne (f : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), f b a = ∑ a, ∑ b ∈ univ.filter (fun b => ε b ≠ ε a), f a b := by sorry
