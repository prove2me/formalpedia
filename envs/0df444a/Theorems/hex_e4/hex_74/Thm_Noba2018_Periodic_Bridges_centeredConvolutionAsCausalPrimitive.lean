-- Prove2me | Theorems.hex_e4.hex_74.Thm_Noba2018_Periodic_Bridges_centeredConvolutionAsCausalPrimitive
-- name    : Noba2018.Periodic.Bridges.centeredConvolutionAsCausalPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:55:53.033042+00:00
-- url     : https://prove2.me/theorems/e474065e-47f2-55ce-9323-7693a501c9c2
-- title:
--   Rewrite the centered barrier convolution using the first scale primitive
-- statement:
--   Apply the fundamental theorem of calculus at a positive barrier and swap the causal triangle.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7f.hex_bc.Thm_Noba2018_Periodic_Bridges_positiveCausalTriangleFubini
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.centeredConvolutionAsCausalPrimitive (W V : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hV : ContinuousOn V (Ici 0))
    (s : ℝ) (hs : 0 < s) :
    convolution W V b (b+s)-W b*Wbar V s =
      ∫ u in Ioo (0:ℝ) s, deriv W (b+u)*Wbar V (s-u) := by sorry
