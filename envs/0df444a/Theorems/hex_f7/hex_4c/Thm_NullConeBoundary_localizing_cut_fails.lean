-- Prove2me | Theorems.hex_f7.hex_4c.Thm_NullConeBoundary_localizing_cut_fails
-- name    : NullConeBoundary.localizing_cut_fails
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:23:21.090447+00:00
-- url     : https://prove2.me/theorems/f74c019a-ee82-4055-94fd-3984f3aa6883
-- title:
--   Vanishing area residual defeats a strongly recovering cutoff test
-- statement:
--   Let $S$ be a symmetric complex-linear area operator and $\psi$ a unit eigenvector. Work under a probability measure $\pi$ with absolutely continuous area marginal for the measurable label $a(y)$. Suppose each field $v_k$ has norm at most one almost everywhere, the mean-square residual $\int\|Sv_k(y)-a(y)v_k(y)\|^2\,d\pi(y)$ tends to zero along a filter, and $e_k\to\psi$ in norm. Assume the residual and both squared overlap scores are integrable. Then for any real $B$ and $\varepsilon<m$, eventually
--
--   $$
--   B\int |\langle e_k,v_k(y)\rangle|^2\,d\pi(y)+\varepsilon<m.
--   $$
--
--   This is the localization obstruction when the external test vector varies with the cutoff.
-- source:
--   Original Prove2Me moving-seed boundary result motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.20), https://arxiv.org/html/2611.34924v1#S5.E20.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped Topology

theorem NullConeBoundary.localizing_cut_fails {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]  {κ : Type*} {F : Filter κ} {π : Measure Y} [IsProbabilityMeasure π]
    {area : Y → ℝ} (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H} (unit : ‖ψ‖ = 1)
    {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ) (v : κ → Y → H)
    (normBound : ∀ k, ∀ᵐ y ∂π, ‖v k y‖ ≤ 1)
    (e : κ → H) (recovers : Tendsto e F (𝓝 ψ))
    (intE : ∀ k, Integrable (fun y => ‖inner ℂ (e k) (v k y)‖^2) π)
    (intQ : ∀ k, Integrable (fun y => ‖inner ℂ ψ (v k y)‖^2) π)
    (intR : ∀ k, Integrable (fun y => ‖S (v k y) - (area y : ℂ) • v k y‖^2) π)
    (localizes : Tendsto (fun k => ∫ y, ‖S (v k y) - (area y : ℂ) • v k y‖^2 ∂π) F (𝓝 0))
    (B : ℝ) {ε m : ℝ} (small : ε < m) :
    ∀ᶠ k in F, B*(∫ y, ‖inner ℂ (e k) (v k y)‖^2 ∂π) + ε < m := by sorry
