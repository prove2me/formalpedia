-- Prove2me | Theorems.hex_f0.hex_a9.Thm_PositivityTheory_ThKEnd_Comp_fockAction_first_eq
-- name    : PositivityTheory.ThKEnd.Comp.fockAction_first_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:38.857579+00:00
-- url     : https://prove2.me/theorems/f0a92bc5-f0d3-50b0-8701-c85f0e33e882
-- title:
--   Comp: fock Action first eq
-- statement:
--   The Comp construction uses the fock Action first eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L135-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L135-L167

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Comp
open MvPolynomial Formalism.BasicNotions.TH
open scoped Classical Matrix
variable {P Q R S : ℕ}

theorem PositivityTheory.ThKEnd.Comp.fockAction_first_eq (t : Bool) (v w : Ix P Q → ℂ) (h : ∀ a, ¬ a.isLeft = t → v a = 0 ∧ w a = 0) (h1 : ∑ a, v a * w a = 1) (f : Pol P Q R S) :
    fockAct1 P Q R S (Matrix.vecMulVec v w) f =
      der (fun c : Ix R S => c.isLeft == t) v w f + ((if t then ((R : ℝ) - S) / 2 else ((S : ℝ) - R) / 2 : ℝ) : ℂ) • f := by sorry
