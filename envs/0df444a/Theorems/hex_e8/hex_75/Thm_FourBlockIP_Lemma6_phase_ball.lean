-- Prove2me | Theorems.hex_e8.hex_75.Thm_FourBlockIP_Lemma6_phase_ball
-- name    : FourBlockIP.Lemma6.phase_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:33:50.904861+00:00
-- url     : https://prove2.me/theorems/e8756fa3-40dc-5dc5-9179-2cb6723ef33a
-- title:
--   Fixed-phase substitution $y=\hat r+Mv$ confines $v$ to a box of radius $\rho/M$ (proof of Lemma 6 / Lig26 Lemma 18)
-- statement:
--   Let $M\ge1$, $V\in\mathbb R^{\ell\times p}$, $w\in\mathbb R^\ell$, $c\in\mathbb R^p$ and $\rho\in\mathbb R$, and suppose the polyhedron of global variables lies in a box:
--
--   $$\{y\in\mathbb R^p: Vy\le w\}\subseteq\{y:\|y-c\|_\infty\le\rho\}.$$
--
--   Then:
--
--   1. every $y\in\mathbb Z^p$ can be written as $y=\hat r+Mv$ with a phase $\hat r\in\{0,1,\dots,M-1\}^p$ and $v\in\mathbb Z^p$;
--   2. for every phase $\hat r\in\mathbb Z^p$, every $v\in\mathbb Z^p$ with $V(\hat r+Mv)\le w$, equivalently $MVv\le w-V\hat r$, satisfies
--   $$\Big\|v-\frac{c-\hat r}{M}\Big\|_\infty\le\frac{\rho}{M}.$$
--
--   In the proof of Lemma 6 (Lemma 18 of [Lig26]) the algorithm guesses the phase $\hat r$ among $M^p$ possibilities and then minimizes the convex extensible fixed-phase objective (16) over $v$. The second statement shows that $v$ ranges over a box of radius at most $\rho$, so the fixed-dimension convex minimization needs only $\log^{O(1)}\rho$ steps.
--
--   **Formalization Note** The box condition is stated coordinatewise. The radius bound $\rho/M\le\rho$ for $M\ge1$ is the one used in the source.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, pp. 21–22, proof of Lemma 18 (= Lemma 6 of the mission source): 'we guess the remainder of each of the coordinates of y modulo M, i.e., we guess the vector r̂ ∈ {0, 1, …, M − 1}^p so that there is an optimal solution to (15) of the form y = r̂ + Mv for some v ∈ Z^p … M V v ≤ w − V r̂ … Since v can be restricted to lie inside a ball of radius ρ'.

import Mathlib

namespace FourBlockIP.Lemma6

theorem phase_ball {p ℓ : ℕ} (M : ℕ) (hM : 1 ≤ M) (V : Matrix (Fin ℓ) (Fin p) ℝ) (w : Fin ℓ → ℝ)
    (c : Fin p → ℝ) (ρ : ℝ)
    (hball : ∀ y : Fin p → ℝ, (∀ i, ∑ j, V i j * y j ≤ w i) → ∀ j, |y j - c j| ≤ ρ) :
    (∀ y : Fin p → ℤ, ∃ rh v : Fin p → ℤ, (∀ j, 0 ≤ rh j ∧ rh j < M) ∧ ∀ j, y j = rh j + M * v j) ∧
    ∀ (rh v : Fin p → ℤ), (∀ i, ∑ j, V i j * ((rh j : ℝ) + M * v j) ≤ w i) →
      ∀ j, |(v j : ℝ) - (c j - rh j) / M| ≤ ρ / M := by sorry

end FourBlockIP.Lemma6
