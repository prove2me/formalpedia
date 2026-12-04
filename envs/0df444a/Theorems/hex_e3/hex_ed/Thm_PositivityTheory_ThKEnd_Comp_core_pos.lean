-- Prove2me | Theorems.hex_e3.hex_ed.Thm_PositivityTheory_ThKEnd_Comp_core_pos
-- name    : PositivityTheory.ThKEnd.Comp.core_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:22.183018+00:00
-- url     : https://prove2.me/theorems/e3edfa0e-f4db-504b-b426-93fc171192dd
-- title:
--   Comp: core pos
-- statement:
--   The Comp construction uses the core pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L78-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/EigenKilling/FockActionFirstEq.lean#L78-L122

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_96.hex_9c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_EigenKilling_FockActionFirstEq
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
variable {I C : Type} [Fintype I] [Fintype C]

theorem PositivityTheory.ThKEnd.Comp.core_pos (p : C → Bool) (S : I → Prop) (k : ℝ) (hk : 0 < k) (hc : Nat.card {c // p c} < Nat.card {a // S a})
    (l : MvPolynomial (I × C) ℂ →ₗ[ℂ] ℂ)
    (h : ∀ v w : I → ℂ, (∀ a, ¬ S a → v a = 0 ∧ w a = 0) → ∑ a, v a * w a = 1 → ∀ f, l (der p v w f) = k * l f) : l = 0 := by sorry
