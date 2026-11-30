-- Prove2me | Theorems.hex_f1.hex_21.Thm_NullConeFocusing_gaussian_probability_of_boundary_energy
-- name    : NullConeFocusing.gaussian_probability_of_boundary_energy
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T08:42:21.521253+00:00
-- url     : https://prove2.me/theorems/f121f004-93b0-5947-8b74-e6cfb4efabac
-- title:
--   Gaussian cut probability lower bound from a finite boundary energy readout
-- statement:
--   Let $(b_j)_{j\in J}$ be a Hilbert basis and let $C$ be a continuous linear cap map. Assume that each $\|Cb_j\|^2$ is the mean of the Gaussian spectral weight $e^{-s}\exp(-(s-c)^2/(2\sigma^2))$ under a probability measure on $[0,s_{\max}]$, with $\sigma>0$. On a dense set, assume the total squared coefficient mass is at least $a\|x\|^2$ and every finite weighted energy sum is at most $E\|x\|^2$. Fix a finite retained set $S$ whose omitted coordinates cost at least $\Lambda>0$, with $E/\Lambda<a$. For a seed $j_0$ and any finite cut $F$, the normalized seed weight satisfies
--
--   $$
--   0<\frac{\|Cb_{j_0}\|^2}{|S|}\leq
--   \frac{\|Cb_{j_0}\|^2}{\sum_{j\in F\cup\{j_0\}}\|Cb_j\|^2}.
--   $$
--
--   The same positive bound applies to every finite cut, given the spectral-weight and boundary-energy hypotheses.
-- source:
--   Original Prove2Me boundary-mode and cap comparison motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.23), https://arxiv.org/html/2611.34924v1#S5.E23.

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

theorem NullConeFocusing.gaussian_probability_of_boundary_energy {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J K : Type*} [DecidableEq J]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (b : HilbertBasis J ℂ H) (C : H →L[ℂ] K)
    (S : Finset I) (A : I → H →L[ℂ] ℂ) (costs : I → ℝ)
    (prepared : Set H) (dense : Dense prepared) {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a)
    (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2)
    {sMax center σ : ℝ} (hσ : 0 < σ) (μ : J → MeasureTheory.Measure (Set.Icc (0:ℝ) sMax))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (weights : ∀ j, ‖C (b j)‖^2 = ∫ s, Real.exp (-s.1) * Real.exp (-((s.1 - center)^2 / (2 * σ^2))) ∂(μ j))
    (seed : J) (cut : Finset J) :
    0 < ‖C (b seed)‖^2 / S.card ∧ ‖C (b seed)‖^2 / S.card ≤
      ‖C (b seed)‖^2 / (∑ j ∈ insert seed cut, ‖C (b j)‖^2) := by sorry
