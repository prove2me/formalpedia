-- Prove2me | Theorems.hex_e5.hex_a9.Thm_NullConeLastCut_uniform_signed_cut_lower_bound
-- name    : NullConeLastCut.uniform_signed_cut_lower_bound
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T21:09:18.454455+00:00
-- url     : https://prove2.me/theorems/e5a915ff-cd37-59ee-9880-aadc19704353
-- title:
--   §5.2, Eq. (5.38) — Uniform lower bound for signed complete-cycle cuts
-- statement:
--   Fix the causal diamond, Gaussian preparation, clock window and signed bounded insertion $X$. Let $P$ range over nonempty finite sets of whole cycles and let $v_P=\sum_{c\in P}u_c$ be the exact reflected cut vector. At each regulator stage, assume mutually orthogonal retained columns recover the corresponding exact columns in norm. Identify their total squared norm with the real trace of the exact positive contraction $A_n$ in the same absolute one-copy normalization.
--
--   Assume a positive regular comparison matrix $S_n$ in the same finite coordinates with cutoff-independent order bounds $\alpha S_n\preceq A_n\preceq\beta S_n$, for $\alpha,\beta>0$. The regular replica floor is $\rho(\operatorname{tr}S_n)^2\le\operatorname{tr}(S_n^2)$ with $\rho>0$, uniform in the stage. Prove that there is an $L\in\mathbb R$ such that
--   $$
--   L\le \operatorname{Re}\langle v_P,Xv_P\rangle
--   $$
--   for every such $P$.
--
--   This lower bound is sufficient for the complete-cycle contradiction when combined with the strict negative-growth estimate under the infinite-dimensional hypothesis. The statement specifies sufficient regulator data for the four-dimensional application. The construction of that regulator, the absolute normalization identity, and the uniform comparison for the exact ordered clock are physical inputs.
-- source:
--   Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, §5.2 and Appendix D.2. This is a sufficient-condition reduction for the physical lower-bound question after Eq. (5.38), with explicit interface assumptions. https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Matrix.Order
open Filter
open scoped BigOperators Topology
open scoped Matrix MatrixOrder ComplexOrder

theorem NullConeLastCut.uniform_signed_cut_lower_bound
    {H Cycle : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq Cycle] [Nonempty Cycle]
    (kept : ℕ → Finset Cycle) (column : ℕ → Cycle → H) (exactColumn : Cycle → H)
    (X : H →L[ℂ] H)
    (size : ℕ → ℕ) (A S : (n : ℕ) → Matrix (Fin (size n)) (Fin (size n)) ℂ)
    (α β ρ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (orthogonal : ∀ n c d, c ≠ d → inner ℂ (column n c) (column n d) = 0)
    (recovers : ∀ c, Tendsto (fun n => if c ∈ kept n then column n c else 0)
      atTop (𝓝 (exactColumn c)))
    (mass : ∀ n, (∑ c ∈ kept n, ‖column n c‖ ^ 2) = (A n).trace.re)
    (positiveA : ∀ n, 0 ≤ A n) (contractionA : ∀ n, A n ≤ 1)
    (nonzeroA : ∀ n, 0 < (A n).trace.re) (positiveS : ∀ n, 0 ≤ S n)
    (lower : ∀ n, α • S n ≤ A n) (upper : ∀ n, A n ≤ β • S n)
    (regular : ∀ n, ρ * (S n).trace.re ^ 2 ≤ ((S n) ^ 2).trace.re) :
    ∃ L : ℝ, ∀ P : Finset Cycle, P.Nonempty →
      L ≤ (inner ℂ (∑ c ∈ P, exactColumn c) (X (∑ c ∈ P, exactColumn c))).re := by sorry
