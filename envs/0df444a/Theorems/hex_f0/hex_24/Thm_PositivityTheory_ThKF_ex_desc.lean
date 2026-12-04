-- Prove2me | Theorems.hex_f0.hex_24.Thm_PositivityTheory_ThKF_ex_desc
-- name    : PositivityTheory.ThKF.ex_desc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:13:29.317823+00:00
-- url     : https://prove2.me/theorems/f024cbce-c079-549f-967d-3e3698738f12
-- title:
--   Th KF: ex desc
-- statement:
--   The Th KF construction uses the ex desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RadOfZero.lean#L49-L51

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] (β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ)

theorem PositivityTheory.ThKF.ex_desc (A : Module.End ℂ Q) (h : ∀ x, β x = 0 → β (A x) = 0) :
    ∃ A' : Module.End ℂ (QR β), ∀ x, A' (mkR β x) = mkR β (A x) := by sorry
