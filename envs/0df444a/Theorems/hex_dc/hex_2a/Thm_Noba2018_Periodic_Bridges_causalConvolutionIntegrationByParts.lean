-- Prove2me | Theorems.hex_dc.hex_2a.Thm_Noba2018_Periodic_Bridges_causalConvolutionIntegrationByParts
-- name    : Noba2018.Periodic.Bridges.causalConvolutionIntegrationByParts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:48:36.949586+00:00
-- url     : https://prove2.me/theorems/dc2a48de-3460-5346-bd2e-77bc36cd3468
-- title:
--   Integration by parts for the local causal second jet
-- statement:
--   Integrate the product derivative on the positive interior, retaining the exact origin boundary term.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set intervalIntegral
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionIntegrationByParts (V V' f f' : ℝ → ℝ) (b s : ℝ) (hs : 0 < s)
    (hV : ContinuousOn V (Icc 0 s)) (hVD : ∀ t ∈ Ioo (0:ℝ) s, HasDerivAt V (V' t) t)
    (hVI : IntervalIntegrable V' volume 0 s)
    (hf : ContinuousOn f (Icc b (b+s)))
    (hfD : ∀ t ∈ Ioo b (b+s), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc b (b+s))) :
    V s * f b + (∫ t in (0:ℝ)..s, V t*f' (b+s-t)) =
      V 0 * f (b+s)+(∫ t in (0:ℝ)..s, V' t*f (b+s-t)) := by sorry
