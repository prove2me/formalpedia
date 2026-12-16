-- Prove2me | Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound
-- name    : Chemotaxis.MinPersistenceAtoms.elliptic_sup_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:31.788885+00:00
-- url     : https://prove2.me/theorems/f18203a5-a640-5399-a60d-37d9764b9552
-- title:
--   Elliptic Neumann upper bound on the unit interval
-- statement:
--   Let $w$ and $f$ be real-valued functions on $\mathbb R$, with $w$ the elliptic profile and $f$ the source. Let $\mu>0$ be the zeroth-order coefficient and $B$ a real bound on the source magnitude. Assume $w$ is continuous on $[0,1]$ and that, at every $y\in(0,1)$, both $w$ and its first derivative $w'$ are differentiable. Assume $w''(y)=\mu w(y)-f(y)$ and $|f(y)|\le B$ for every such $y$, where $w''$ is the derivative of $w'$ and $|\cdot|$ denotes absolute value. Impose the homogeneous Neumann conditions as one-sided limits of $w'$, with $w'(y)\to 0$ as $y$ approaches $0$ from the right and as $y$ approaches $1$ from the left. Then, at every $x\in[0,1]$,
--   $$
--   w(x)\le \frac{B}{\mu}.
--   $$
--
--   This estimate bounds the elliptic profile from above by the source magnitude bound divided by the positive zeroth-order coefficient, including at both endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMinPersistenceAtoms.lean, lines 196-356, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

theorem Chemotaxis.MinPersistenceAtoms.elliptic_sup_bound
    {w Src : ℝ → ℝ} {μ B : ℝ} (hμ : 0 < μ)
    (hcont : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ w y)
    (hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv w) y)
    (hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) y = μ * w y - Src y)
    (hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1, |Src y| ≤ B)
    (hNeu0 : Filter.Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hNeu1 : Filter.Tendsto (deriv w) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, w x ≤ B / μ := by sorry
