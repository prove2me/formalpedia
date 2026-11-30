-- Prove2me | Theorems.hex_fc.hex_80.Thm_MeasureTheory_exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
-- name    : MeasureTheory.exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:19.7059+00:00
-- url     : https://prove2.me/theorems/fc804f16-ad57-5752-8c03-a1df24359742
-- title:
--   Measure Theory: exists seq tendsto ae of tendsto e Lp Norm one
-- statement:
--   Convergence in L^1 yields an a.e.-convergent subsequence.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/ConvergenceL1Subseq.lean#L15-L24
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/ConvergenceL1Subseq.lean#L15-L24

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
set_option autoImplicit false
open Filter
open MeasureTheory
variable {α E : Type*} {m : MeasurableSpace α} {mu : Measure α}

theorem MeasureTheory.exists_seq_tendsto_ae_of_tendsto_eLpNorm_one
    [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) mu)
    (hg : AEStronglyMeasurable g mu)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) (1 : ENNReal) mu) atTop (nhds 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂mu, Tendsto (fun i => f (ns i) x) atTop (nhds (g x)) := by sorry
