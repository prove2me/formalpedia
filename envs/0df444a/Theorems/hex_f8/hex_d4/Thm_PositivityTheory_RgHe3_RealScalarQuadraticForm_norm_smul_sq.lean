-- Prove2me | Theorems.hex_f8.hex_d4.Thm_PositivityTheory_RgHe3_RealScalarQuadraticForm_norm_smul_sq
-- name    : PositivityTheory.RgHe3.RealScalarQuadraticForm.norm_smul_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:28:47.882495+00:00
-- url     : https://prove2.me/theorems/f8d47914-cc2a-5d59-aea3-af5b1d33f3cd
-- title:
--   Real Scalar Quadratic Form: norm smul sq
-- statement:
--   The Real Scalar Quadratic Form construction uses the norm smul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealScalarParts/PartsOfSquareIdentity.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealScalarParts/PartsOfSquareIdentity.lean#L19-L20

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_79.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealScalarParts_PartsOfSquareIdentity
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
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.RealScalarQuadraticForm
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M}

theorem PositivityTheory.RgHe3.RealScalarQuadraticForm.norm_smul_sq (c : ℝ) (y : M) : ‖(c : ℂ) • y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by sorry
