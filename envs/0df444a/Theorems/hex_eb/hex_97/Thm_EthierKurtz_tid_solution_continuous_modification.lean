-- Prove2me | Theorems.hex_eb.hex_97.Thm_EthierKurtz_tid_solution_continuous_modification
-- name    : EthierKurtz.tid_solution_continuous_modification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:36:22.781571+00:00
-- url     : https://prove2.me/theorems/eb9706f2-77b3-46b5-82f3-cd4c82746466
-- title:
--   Solutions of the diffusion martingale problem have continuous modifications
-- statement:
--   **Path regularity of diffusion martingale-problem solutions.**
--
--   Let $a:[0,\infty)\times\mathbb R^d\to L(\mathbb R^d)$ and $b:[0,\infty)\times\mathbb R^d\to\mathbb R^d$ be Borel measurable and bounded on compact sets, with $a(t,x)$ nonnegative ($\langle u,a(t,x)u\rangle\ge0$). Assume the growth bound: there is $K$ with
--   $$\|a(t,x)\|\le K(1+|x|^2),\qquad \langle x,b(t,x)\rangle\le K(1+|x|^2)\qquad(t\ge0,\ x\in\mathbb R^d).$$
--
--   Let $E=\mathbb R^d$ and $G_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+b(t,x)\cdot\nabla f(x)$. A *solution* of the martingale problem for $(G_t,\mu)$ on $(\Omega,\mathcal F,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that for all $f\in C_c^\infty(E)$, $0\le s\le t$, times $r_1,\dots,r_n\le s$ and bounded continuous $h_i$,
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^tG_uf(X_u)\,du\Big)\prod_i h_i(X_{r_i})\Big]=0.$$
--
--   **Claim.** Every solution $X$ on a probability space $(\Omega,\mathcal F,P)$ has a modification $Y$ with continuous paths. That is, there is $Y:[0,\infty)\times\Omega\to\mathbb R^d$ such that:
--
--   1. $t\mapsto Y_t(\omega)$ is continuous for every $\omega$;
--   2. each $Y_t$ is $\mathcal F$-measurable;
--   3. $Y_t=X_t$ $P$-almost surely for every $t\ge0$.
--
--   This is the sample-path regularity step that lets martingale-problem arguments use stopping times. Locality of the second-order operator gives the moment bound $E[(f(X_t)-f(X_s))^4]\le C(t-s)^2$ for $f\in C_c^\infty$. The growth bound prevents explosion, so the continuous version stays in $\mathbb R^d$.
-- source:
--   Standard path-regularity step used in the proof of Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Theorem 1.7 (printed pp. 370–371). See Chapter 4, Section 3, Theorem 3.6 (regular modifications of martingale-problem solutions), Kolmogorov's continuity criterion (Chapter 3, Section 10), and the non-explosion argument under the growth condition (Stroock–Varadhan, Multidimensional Diffusion Processes, 1979, Chapter 10).

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem tid_solution_continuous_modification (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => Y t w)) ∧ (∀ t, Measurable (Y t)) ∧
              ∀ t, Y t =ᵐ[P] X t := by sorry
