-- Prove2me | Theorems.hex_e1.hex_30.Thm_PositivityTheory_ThKEnd_Grp_eqs_zero
-- name    : PositivityTheory.ThKEnd.Grp.eqs_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:34.195046+00:00
-- url     : https://prove2.me/theorems/e130623b-718f-596a-ad62-c5b1017fee38
-- title:
--   Grp: eqs zero
-- statement:
--   The Grp construction uses the eqs zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L204-L206

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}

theorem PositivityTheory.ThKEnd.Grp.eqs_zero {p x : Matrix n n R} : eqs c J e f p x = 0 ↔ xᵀ * J + J * x.map c = 0 ∧ Tri e f x ∧ x * p = 0 := by sorry
