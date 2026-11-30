-- Prove2me | Theorems.hex_df.hex_32.Thm_EthierKurtz_tid_exists_of_local_wellposed
-- name    : EthierKurtz.tid_exists_of_local_wellposed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:56:20.371017+00:00
-- url     : https://prove2.me/theorems/df322e34-d5fb-475e-a947-b37ffecd7613
-- title:
--   Local well-posedness and the growth bound imply existence for the diffusion martingale problem
-- statement:
--   **Localization of existence for the time-inhomogeneous diffusion martingale problem.**
--
--   This is the existence half of the localization theory of Ethier–Kurtz, Chapter 4, Section 6 (Theorem 6.3), in the time-dependent diffusion setting. Non-explosion is supplied by a quadratic growth bound.
--
--   Let $a,b$ be Borel measurable and bounded on compact subsets of $[0,\infty)\times\mathbb R^d$, with $a\ge0$. Assume there is $K$ with
--   $$\|a(t,x)\|\le K(1+|x|^2),\qquad x\cdot b(t,x)\le K(1+|x|^2).$$
--   Assume the following **local well-posedness** property. For every point $x_0$ and horizon $T$ there are a radius $r>0$ and bounded measurable coefficients $(a',b')$, with $a'\ge0$, such that:
--
--   1. $(a',b')=(a,b)$ on $[0,T]\times B(x_0,r)$;
--   2. **existence:** for every time shift $s\ge0$ and every initial law $\nu$, the martingale problem for the shifted coefficients $(a'(s+\cdot,\cdot),b'(s+\cdot,\cdot))$ with initial law $\nu$ has a solution with continuous paths;
--   3. **uniqueness:** for every $s$ and $\nu$, continuous-path solutions of that problem have unique one-dimensional marginals.
--
--   **Claim.** For every initial law $\mu$, the martingale problem for $(a,b,\mu)$ has a solution with continuous sample paths on some probability space.
--
--   A *solution* of the martingale problem for $(G_t,\mu)$, $G_tf=\tfrac12\sum_{ij}a_{ij}(t,\cdot)\partial_{ij}f+b(t,\cdot)\cdot\nabla f$, on a probability space $(\Omega,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that for all $f\in C_c^\infty(\mathbb R^d)$, $0\le s\le t$, history times $r_i\le s$ and bounded continuous $h_i$,
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^tG_uf(X_u)\,du\Big)\prod_ih_i(X_{r_i})\Big]=0.$$
--
--   The proof patches local solutions together along successive exit times from small balls. The growth condition prevents explosion.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 4, Section 6, Theorem 6.3 (existence by localization under non-explosion); Stroock–Varadhan, Multidimensional Diffusion Processes (1979), Chapter 10 (explosion criteria under quadratic growth); used for Ethier–Kurtz Chapter 8, Theorem 1.7.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem tid_exists_of_local_wellposed (d : ℕ) [NeZero d]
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
    (hloc : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        Measurable a' ∧ Measurable b' ∧ (∀ z u, 0 ≤ inner ℝ u (a' z u)) ∧
        (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), t ≤ T → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x)) ∧
        (∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) ∧
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X) ∧
        ∀ (s : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
          ∀ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∀ P : Measure Ω, IsProbabilityMeasure P →
              ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => X t w)) →
                SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                  (fun z => b' (s + z.1, z.2)) ν P X →
                ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
                  letI : MeasurableSpace Ω' := m'
                  ∀ Q : Measure Ω', IsProbabilityMeasure Q →
                    ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                      (∀ w, Continuous (fun t => Y t w)) →
                      SolvesTimeInhomogeneousDiffusion (fun z => a' (s + z.1, z.2))
                        (fun z => b' (s + z.1, z.2)) ν Q Y →
                      ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ P : Measure Ω, IsProbabilityMeasure P ∧
        ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) ∧
          SolvesTimeInhomogeneousDiffusion a b μ P X := by sorry
