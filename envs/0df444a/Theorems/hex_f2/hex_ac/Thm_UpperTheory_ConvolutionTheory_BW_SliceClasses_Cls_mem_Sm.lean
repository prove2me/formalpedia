-- Prove2me | Theorems.hex_f2.hex_ac.Thm_UpperTheory_ConvolutionTheory_BW_SliceClasses_Cls_mem_Sm
-- name    : UpperTheory.ConvolutionTheory.BW.SliceClasses.Cls.mem_Sm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:51:44.594144+00:00
-- url     : https://prove2.me/theorems/f2ac8a6c-98e4-53b2-8305-85f5ba9e1a44
-- title:
--   Cls: mem Sm
-- statement:
--   The Cls construction uses the mem Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/IntegrableChart.lean#L86-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/IntegrableChart.lean#L86-L100

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_a3.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_IntegrableChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.ConstTermSmooth UpperTheory.V.Cm
open scoped ContDiff
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (p : Y → GA E a) (w : Y → ℂ)
variable {ν p w} {Gd : Sm E a → Prop} [IsFiniteMeasure ν]

theorem UpperTheory.ConvolutionTheory.BW.SliceClasses.Cls.mem_Sm (h : Cls ν p w Gd) {F : Sm E a} (hF : Gd F) : avg ν p w F.1 ∈ Sm E a := by sorry
