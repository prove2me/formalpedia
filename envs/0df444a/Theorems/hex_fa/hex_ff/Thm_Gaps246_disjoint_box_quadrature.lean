-- Prove2me | Theorems.hex_fa.hex_ff.Thm_Gaps246_disjoint_box_quadrature
-- name    : Gaps246.disjoint_box_quadrature
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:11:12.364635+00:00
-- url     : https://prove2.me/theorems/faffc19e-d08e-558e-a477-96a6fc694fa5
-- title:
--   Upper quadrature bound for disjoint boxes and a simplex-supported profile
-- statement:
--   For a smooth profile supported on the unit simplex in any dimension, a weighted sum of its squared values over a finite collection of disjoint boxes in $[0,2]^k$ is at most the simplex integral plus $C_G E$. Each weight is the box volume and each sample is within coordinate distance $E$ of its entire box. The boxes need not cover the simplex.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), Arithmetic/Mertens/CoprimeHarmonic (harmonic estimates), with a separate elementary prime-factor error argument. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
import Mathlib
open MeasureTheory Finset
open scoped PrimeGaps

theorem Gaps246.disjoint_box_quadrature {k : ℕ} (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) G) (hs : Function.support G ⊆ 𝓡 k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : Finset (Fin k → ℕ)) (l u t : ℕ → ℝ) (E : ℝ),
      0 ≤ E → (∀ i j, i < j → u i ≤ l j) →
      (∀ r ∈ D, ∀ i, 0 ≤ l (r i) ∧ l (r i) ≤ u (r i) ∧ u (r i) ≤ 2 ∧
        0 ≤ t (r i) ∧ t (r i) ≤ 2 ∧ t (r i) - E ≤ l (r i) ∧ u (r i) ≤ t (r i) + E) →
      (∑ r ∈ D, G (WithLp.toLp 2 (fun i => t (r i))) ^ 2 *
        ∏ i, (u (r i) - l (r i))) ≤ (∫ x in 𝓡 k, (G x)^2) + C * E := by sorry
