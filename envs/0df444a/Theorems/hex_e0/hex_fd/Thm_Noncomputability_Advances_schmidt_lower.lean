-- Prove2me | Theorems.hex_e0.hex_fd.Thm_Noncomputability_Advances_schmidt_lower
-- name    : Noncomputability.Advances.schmidt_lower
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:13:13.312663+00:00
-- url     : https://prove2.me/theorems/e0fdf21f-ad89-5788-8a27-203ddb1e6644
-- title:
--   Normalized Schmidt truncation realizes any positive spectral mass
-- statement:
--   Let $X$ be the complex coefficient matrix of a bipartite unit vector, so $\rho=XX^*$ is a density matrix. Write $\lambda_i$ for the eigenvalues of $\rho$, counted with multiplicity. Fix a set $S$ of eigenvalue indices whose total weight $m=\sum_{i\in S}\lambda_i$ is positive. There exists a matrix $Y$ of the same size as $X$ with
--
--   $$
--   \operatorname{rank}Y\le |S|,\qquad
--   \operatorname{Tr}(YY^*)=1,\qquad
--   |\operatorname{Tr}(XY^*)|^2=m.
--   $$
--
--   The selected Schmidt components yield a trial vector of controlled rank whose squared overlap is exactly their total probability.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Schmidt truncation formula, lines 1931–1935 and 1956–1964.

import Definitions.hex_9f.hex_2f.Def_NCAnalytic
open Nonadditivity.Entropy
open scoped Matrix

theorem Noncomputability.Advances.schmidt_lower {E B : Type} [Fintype E] [Fintype B] [DecidableEq E] (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (s : Finset E) (hs : 0 < ∑ i ∈ s, ρ.weights i) :
    ∃ Y : Matrix E B ℂ, Y.rank ≤ s.card ∧ (Y * Yᴴ).trace = 1 ∧
      Complex.normSq (X * Yᴴ).trace = ∑ i ∈ s, ρ.weights i := by sorry
