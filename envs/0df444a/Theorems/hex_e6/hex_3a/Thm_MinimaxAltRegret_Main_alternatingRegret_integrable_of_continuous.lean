-- Prove2me | Theorems.hex_e6.hex_3a.Thm_MinimaxAltRegret_Main_alternatingRegret_integrable_of_continuous
-- name    : MinimaxAltRegret.Main.alternatingRegret_integrable_of_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:21.197803+00:00
-- url     : https://prove2.me/theorems/e63a2bb3-d34b-5c89-8a57-7ee22879f895
-- title:
--   Integrability and comparator lower bound for alternating regret with continuous bounded losses
-- statement:
--   Let $X$ be a nonempty subset of a topological space $A$ equipped with a measurable structure in which open sets are measurable, let $(\Omega,\mu)$ be a finite measure space, and let $x_0,x_1,\dots:\Omega\to X$ be measurable actions. Let $f_0,\dots,f_{T-1}:A\to\mathbb R$ be continuous losses with $|f_t|\le M$ on $X$. Then the realized alternating regret
--
--   $$R(\omega)=\sup_{u\in X}\sum_{t=0}^{T-1}\Bigl(f_t(x_t(\omega))+f_t(x_{t+1}(\omega))-2f_t(u)\Bigr)$$
--
--   is $\mu$-integrable, and for every comparator $u\in X$ and every $\omega$, $R(\omega)$ is at least the regret $R_T(u)(\omega)$ against the fixed comparator $u$.
--
--   This is the measure-theoretic bookkeeping needed in every lower bound of the paper (Theorems 3.1 and 4.1 and Lemma B.1): the supremum is taken pathwise before the expectation, and the lower bounds evaluate it at one explicitly constructed comparator.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 3 (PDF p. 4), Section 2, definition of the alternating regret Reg_T^alt and Reg_T^alt(u)

import Mathlib
import Definitions.hex_fe.hex_e9.Def_MinimaxAltRegret_Main_Protocol

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem alternatingRegret_integrable_of_continuous {A : Type} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Set A) (T : ℕ) (f : ℕ → A → ℝ)
    (x : ℕ → Ω → X) (hx : ∀ t, Measurable (x t)) (hc : ∀ t < T, Continuous (f t))
    (M : ℝ) (hb : ∀ t < T, ∀ a ∈ X, |f t a| ≤ M) (u : A) (hu : u ∈ X) :
    Integrable (fun ω => alternatingRegret X T f (fun t => (x t ω).val)) μ ∧
    ∀ ω, comparatorRegret T f (fun t => (x t ω).val) u ≤
      alternatingRegret X T f (fun t => (x t ω).val) := by sorry
end MinimaxAltRegret.Main
