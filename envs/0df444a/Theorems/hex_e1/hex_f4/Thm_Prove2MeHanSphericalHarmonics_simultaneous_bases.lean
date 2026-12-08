-- Prove2me | Theorems.hex_e1.hex_f4.Thm_Prove2MeHanSphericalHarmonics_simultaneous_bases
-- name    : Prove2MeHanSphericalHarmonics.simultaneous_bases
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:40:40.559346+00:00
-- url     : https://prove2.me/theorems/e1f41a69-abcc-591b-b74c-4284b6159320
-- title:
--   Simultaneous strong norm growth for a single choice of bases
-- statement:
--   For every sphere dimension n≥2, there are real orthonormal bases of each positive degree k so that, for each p in (2,∞], the Lp norm of every basis vector is between two positive constants depending only on n and p times k to the sharp Sogge exponent. [Original source](https://arxiv.org/html/2609.14023v3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/han-spherical-harmonic-saturation/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/han-spherical-harmonic-saturation/AUDIT.md)
-- source:
--   Xiaolong Han, Problem 1 and equation (1.1), https://arxiv.org/html/2609.14023v3

import Definitions.hex_1a.hex_50.Def_Prove2MeHanSphericalHarmonics

open Prove2MeHanSphericalHarmonics

open scoped BigOperators

theorem Prove2MeHanSphericalHarmonics.simultaneous_bases (n : ℕ) (hn : 2 ≤ n) :
    ∃ size : ℕ → ℕ, ∃ b : ∀ k : ℕ, Fin (size k) → Poly n,
      (∀ k : ℕ, 1 ≤ k → BasisOf k (b k)) ∧
      ∀ p : ENNReal, 2 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ i : Fin (size k),
          c*(k : ℝ)^(exponent n p) ≤ harmonicNorm (b k i) p ∧
          harmonicNorm (b k i) p ≤ C*(k : ℝ)^(exponent n p) := by sorry
