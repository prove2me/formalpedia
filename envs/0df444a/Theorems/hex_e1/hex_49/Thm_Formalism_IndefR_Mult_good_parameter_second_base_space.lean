-- Prove2me | Theorems.hex_e1.hex_49.Thm_Formalism_IndefR_Mult_good_parameter_second_base_space
-- name    : Formalism.IndefR.Mult.good_parameter_second_base_space
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:18:58.199052+00:00
-- url     : https://prove2.me/theorems/e1498e24-6490-5e80-b4a9-ab5876503bb2
-- title:
--   Mult: good parameter second base space
-- statement:
--   The Mult construction uses the good parameter second base space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MultGood.lean#L161-L165

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Mult.good_parameter_second_base_space (D : D7) (eta : D.what₂.Tau → ℚ) (h : ∀ τ, eta τ = 1 / 2 ∨ eta τ = -(1 / 2))
    (τ : D.what₂.Tau) :
    GoodPar (D.sp.Y 0).rank ((D.sp.Y 0).sig (tauE D τ)).1 ((D.sp.Y 0).sig (tauE D τ)).2
      (parB (tparHC D eta h) 0 τ) := by sorry
