-- Prove2me | Theorems.hex_e8.hex_c9.Thm_EthierKurtz_levy_type_rcll_unique_of_local
-- name    : EthierKurtz.levy_type_rcll_unique_of_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:53:02.399333+00:00
-- url     : https://prove2.me/theorems/e8c9ac1d-242d-4fdc-94ec-271008244a62
-- title:
--   Localization: local well-posedness implies one-dimensional uniqueness for càdlàg solutions
-- statement:
--   For coefficients $(a,b,\nu)$ write $w(y)=\frac{|y|^2}{1+|y|^2}$ and let $L_t$ be the compensated Lévy-type operator
--   $$L_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy).$$
--   A solution of the martingale problem for $(L_t,\mu)$ is a jointly measurable process $X$ on a probability space with $X_0\sim\mu$ and
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0$$
--   for all $f\in C_c^\infty(\mathbb R^d)$, $0\le r_1,\dots,r_n\le s\le t$ and bounded continuous $h_i$. The time-shifted problem from time $s$ uses the coefficients $(t,x)\mapsto(a,b,\nu)(t+s,x)$.
--
--   **Setting.** Let $(a,b,\nu)$ be Borel measurable and bounded, with $\int w\,d\nu(t,x,\cdot)<\infty$ and, for every Borel $\Gamma$, $(t,x)\mapsto\int_\Gamma w\,d\nu(t,x,\cdot)$ measurable and bounded. Assume the problem is *locally well posed*: for every $(s_0,x_0)\in[0,\infty)\times\mathbb R^d$ there are $\delta>0$, $r>0$ and coefficients $(a',b',\nu')$ with the same regularity such that
--
--   1. $(a',b',\nu')(t,x)=(a,b,\nu)(t,x)$ whenever $s_0\le t\le s_0+\delta$ and $|x-x_0|<r$;
--   2. for every start time $s\ge 0$ and every initial law $\mu'$ the time-shifted problem for $(a',b',\nu')$ has a solution with càdlàg paths;
--   3. for every $s\ge0$ and $\mu'$, any two solutions of the time-shifted problem for $(a',b',\nu')$ with initial law $\mu'$ have the same one-dimensional distributions.
--
--   **Statement.** Then for every probability measure $\mu$, any two solutions of the martingale problem for $(a,b,\nu)$ with initial law $\mu$ whose sample paths are all càdlàg have the same one-dimensional distributions: $P_1\circ(X^{(1)}_t)^{-1}=P_2\circ(X^{(2)}_t)^{-1}$ for all $t\ge0$.
--
--   This is the localization principle for martingale problems (Ethier–Kurtz, Chapter 4, Section 6; Stroock–Varadhan, Theorem 6.6.1): uniqueness is a local property in space–time. It reduces the uniqueness for continuous, pointwise elliptic covariances to the case of covariances uniformly close to a constant matrix.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Section 6 (localization, Theorems 6.1–6.3, pp. 216–221); D. W. Stroock and S. R. S. Varadhan, Multidimensional Diffusion Processes, Springer 1979, Theorem 6.6.1; D. W. Stroock, Z. Wahrsch. verw. Gebiete 32 (1975) 209–244.

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_rcll_unique_of_local (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (hreg : Measurable a ∧ Measurable b ∧ (∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) ∧
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) ∧
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
          ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M))
    (hloc : ∀ (s₀ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)), ∃ δ : ℝ≥0, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ν' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
        (Measurable a' ∧ Measurable b' ∧ (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν' z)) ∧
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)) ∧
          ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)| ≤ M)) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), s₀ ≤ t → t ≤ s₀ + δ → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x) ∧ ν' (t, x) = ν (t, x)) ∧
        (∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ' →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun u => X u w) (Set.Ici t) t) ∧
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun u => X u w) (𝓝[<] t) (𝓝 l)) ∧
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                  (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P X) ∧
        ∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ' →
          ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
            letI : MeasurableSpace Ω₁ := m₁
            ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
              ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                  (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P₁ X₁ →
                ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
                  letI : MeasurableSpace Ω₂ := m₂
                  ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                    ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                      EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                        (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P₂ X₂ →
                      ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₁ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₁ s w) (𝓝[<] t) (𝓝 l)) →
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₂ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₂ s w) (𝓝[<] t) (𝓝 l)) →
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by sorry
