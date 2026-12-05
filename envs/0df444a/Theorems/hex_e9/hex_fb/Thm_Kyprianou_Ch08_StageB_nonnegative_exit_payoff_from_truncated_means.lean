-- Prove2me | Theorems.hex_e9.hex_fb.Thm_Kyprianou_Ch08_StageB_nonnegative_exit_payoff_from_truncated_means
-- name    : Kyprianou.Ch08.StageB.nonnegative_exit_payoff_from_truncated_means
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:58.736484+00:00
-- url     : https://prove2.me/theorems/e9fb41aa-0451-51bf-8739-6e4465043e85
-- title:
--   An increasing finite-clock approximation recovers integrability and expectation
-- statement:
--   A nonnegative payoff restricted to increasing events covering almost every path has the displayed finite limit as its expectation whenever the truncated expectations converge to that finite value; the full payoff is then integrable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.nonnegative_exit_payoff_from_truncated_means {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f P) (hfn : 0 ≤ f)
    (A : ℕ → Set Ω) (hA : Monotone A)
    (hcover : ∀ᵐ w ∂P, ∃ n, w ∈ A n)
    (hI : ∀ n, Integrable ((A n).indicator f) P)
    (a : ℝ) (ha : 0 ≤ a)
    (hlim : Tendsto (fun n => ∫ w, (A n).indicator f w ∂P) atTop (𝓝 a)) :
    Integrable f P ∧ (∫ w, f w ∂P) = a := by sorry
