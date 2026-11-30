-- Prove2me | Theorems.hex_f6.hex_3e.Thm_EthierKurtz_levy_type_approximate_solutions_tight
-- name    : EthierKurtz.levy_type_approximate_solutions_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:09:18.849798+00:00
-- url     : https://prove2.me/theorems/f63e2384-51da-5b68-9b38-27fdbab914c6
-- title:
--   Uniform tightness of asymptotic solutions of a Lévy-type martingale problem
-- statement:
--   Uniform tightness of approximate solutions of a Lévy-type martingale problem.
--
--   Let $a:\mathbb R_{\ge0}\times\mathbb R^d\to\mathbb R^{d\times d}$ and $b:\mathbb R_{\ge0}\times\mathbb R^d\to\mathbb R^d$ be bounded measurable coefficients, and let $\nu(t,x)$ be Lévy measures with $\int \frac{|y|^2}{1+|y|^2}\,\nu(t,x)(dy)<\infty$ such that, for every Borel set $\Gamma$, the map $z\mapsto\int_\Gamma\frac{|y|^2}{1+|y|^2}\,\nu(z)(dy)$ is continuous and bounded. Let $L$ be the Lévy-type operator
--   $$
--   Lf(t,x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_{ij}f(x)+b(t,x)\cdot\nabla f(x)+\int\Big(f(x+y)-f(x)-\frac{y\cdot\nabla f(x)}{1+|y|^2}\Big)\nu(t,x)(dy).
--   $$
--   Let $X^n$ be jointly measurable processes on probability spaces $(\Omega_n,P_n)$ with $X^n_0\sim\mu$ such that:
--
--   1. each $X^n$ is individually bounded in probability and continuous in probability on every compact time interval $[0,T]$;
--   2. the $X^n$ solve the martingale problem for $L$ asymptotically: for every $f\in C_c^\infty(\mathbb R^d)$, $T\ge0$ and $\varepsilon>0$ there is $n_0$ such that for all $n\ge n_0$, all $0\le s\le t\le T$, all times $r_1,\dots,r_k\le s$ and all bounded continuous $h_1,\dots,h_k$ with $\|h_i\|_\infty\le1$,
--   $$
--   \Big|E_{P_n}\Big[\Big(f(X^n_t)-f(X^n_s)-\int_s^t Lf(u,X^n_u)\,du\Big)\prod_{i}h_i(X^n_{r_i})\Big]\Big|\le\varepsilon .
--   $$
--
--   Then the family is uniformly tight and uniformly continuous in probability on compact time intervals: for every $T$ and $\varepsilon>0$ there are $R$ and $\delta>0$ with $P_n(|X^n_t|>R)\le\varepsilon$ and $P_n(|X^n_t-X^n_s|>\varepsilon)\le\varepsilon$ for all $n$ and all $s,t\le T$ with $|t-s|\le\delta$.
--
--   These are exactly the hypotheses of the finite-dimensional compactness lemma used to construct solutions of the martingale problem as limits of approximations.
--
--   **Formalization Note.** $\mathbb R^d$ is `EuclideanSpace ℝ (Fin d)`, matrices are continuous linear maps, and $Lf(t,x)$ is `EthierKurtz.levyTypeOperator a b ν f t x`.
-- source:
--   S. N. Ethier and T. G. Kurtz, Markov Processes: Characterization and Convergence, Wiley 1986, Chapter 4, Section 5 (Lemma 5.1, Theorem 5.4: existence of solutions by tightness of approximate solutions) and Chapter 8, Section 3 (Theorem 3.3, existence part for the Lévy-type operator (3.21)); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975), 209-244, Section 3

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal BoundedContinuousFunction

theorem EthierKurtz.levy_type_approximate_solutions_tight (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (Ωs : ℕ → Type) [mΩ : ∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [hP : ∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ)
    (htight1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε)
    (hcont1 : ∀ n (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε)
    (happrox : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ i, r i ≤ s) →
          ∀ h : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ, (∀ i, ‖h i‖ ≤ 1) →
            |∫ w, (f (X n t w) - f (X n s w) -
                ∫ u in (s : ℝ)..(t : ℝ),
                  EthierKurtz.levyTypeOperator a b ν f u.toNNReal (X n u.toNNReal w)) *
                ∏ i, h i (X n (r i) w) ∂P n| ≤ ε) :
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ n, ∀ t : ℝ≥0, t ≤ T →
      P n {w | R < ‖X n t w‖} ≤ ENNReal.ofReal ε) ∧
    (∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      dist s t ≤ δ → P n {w | ε < ‖X n t w - X n s w‖} ≤ ENNReal.ofReal ε) := by sorry
