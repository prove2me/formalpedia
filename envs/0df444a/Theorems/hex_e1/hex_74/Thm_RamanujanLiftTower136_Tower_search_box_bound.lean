-- Prove2me | Theorems.hex_e1.hex_74.Thm_RamanujanLiftTower136_Tower_search_box_bound
-- name    : RamanujanLiftTower136.Tower.search_box_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:13.141104+00:00
-- url     : https://prove2.me/theorems/e17488b5-8c3f-42ce-8513-0febe05b1e80
-- title:
--   Coordinate bound (7.4) and search box $|m_s|\le 21p^{1/4}$ (7.5)
-- statement:
--   This formalizes the coordinate bound (7.4) and the search box (7.5) that make the generator search of Proposition 7.2 complete. The constant in the middle of (7.4) is corrected.
--
--   1. **Cauchy–Schwarz for a Gram matrix.** Let $M$ be a real positive-definite $n\times n$ matrix and $m\in\mathbb R^n$. Then for every coordinate $s$,
--   $$m_s^2\le (M^{-1})_{ss}\; m^{\mathsf T}Mm .$$
--
--   2. **Constants.** With the maximal diagonal entry $(M^{-1})_{ss}\le 828/17$ of the source's Gram certificate and the trace bound $m^{\mathsf T}Mm=\operatorname{Tr}_{F/\mathbb Q}\operatorname{nrd}(x)=\pi_1+\pi_2\le 2\sqrt{17}\sqrt p$ for balanced $\pi$,
--   $$\frac{828}{17}\cdot2\sqrt{17}<402<441=21^2,\qquad\text{but}\qquad \frac{828}{17}\cdot 2\sqrt{17}>212 .$$
--   The product is $1656/\sqrt{17}\approx401.6$. So the source's intermediate bound "$<212\sqrt p$" in (7.4) should read "$<402\sqrt p$".
--
--   3. **The box (7.5) is still valid.** For $p>0$, if $m_s^2\le\frac{828}{17}Q$ and $Q\le2\sqrt{17}\sqrt p$, then
--   $$|m_s|<21\,p^{1/4}.$$
--   Hence every solution of $\operatorname{nrd}(x)=\pi$ lies in the box $|m_s|\le\lceil 21p^{1/4}\rceil$.
--
--   **Formalization Note** $p^{1/4}$ is written $\sqrt{\sqrt p}$. Part 1 is stated for an arbitrary positive-definite matrix; the source applies it to the Gram matrix of $\operatorname{Tr}_{F/\mathbb Q}\operatorname{nrd}$ in the basis (7.3).
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 7.1, equations (7.4)-(7.5): 'Its inverse has maximal diagonal entry 828/17. If nrd(x) = π with π balanced, Cauchy–Schwarz for the M-inner product yields m_s^2 ≤ (M^{-1})_ss m^T M m ≤ 828/17 · 2√17 √p < 212√p. Thus every solution is found in the completely specified box |m_s| ≤ ⌈21 p^{1/4}⌉'

import Mathlib
open Matrix

theorem RamanujanLiftTower136.Tower.search_box_bound :
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), M.PosDef → ∀ (m : Fin n → ℝ) (s : Fin n),
      m s ^ 2 ≤ M⁻¹ s s * (m ⬝ᵥ (M *ᵥ m))) ∧
    ((828 / 17 : ℝ) * (2 * Real.sqrt 17) < 402 ∧ (402 : ℝ) < 21 ^ 2 ∧
      212 < (828 / 17 : ℝ) * (2 * Real.sqrt 17)) ∧
    (∀ p ms Q : ℝ, 0 < p → ms ^ 2 ≤ 828 / 17 * Q → Q ≤ 2 * Real.sqrt 17 * Real.sqrt p →
      |ms| < 21 * Real.sqrt (Real.sqrt p)) := by sorry
