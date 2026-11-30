-- Prove2me | Theorems.hex_f3.hex_9a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_3
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:19.419699+00:00
-- url     : https://prove2.me/theorems/f39a81f6-4d27-40d4-9f79-9ec36bbd56ba
-- title:
--   The mesa construction takes values in [1/3, 2/3] (FGHS25 Lemma 4.3)
-- statement:
--   **Lemma 4.3** (FGHS25). Let $\ell=1/N$ for some $N\in\mathbb N$, $N\ge1$, let $\Gamma>0$, and for every grid point $p\in G=\{0,\ell,2\ell,\dots,1\}^2$ let
--   $$A^p=(a^p_c,a^p_r,a^p_t,a^p_l,a^p_b)\in[0.4,0.6]^5,\qquad g^p\in[-0.01,0.01]^2 .$$
--   Then for all $x\in[0,1]^2$,
--   $$\max_{p\in G} M\big(x;p,A^p,g^p\big)\in[1/3,\,2/3].$$
--
--   The lower bound guarantees that a mesa which is non-positive at $x$ (Lemma 4.2) never attains the maximum. Together with Lemma 4.2 this makes the mesa construction locally determined by the mesas of adjacent grid points.
--
--   **Formalization Note** The maximum is `mesaMax N Γ A g x`; data are indexed by grid indices $(i,j)\in\{0,\dots,N\}^2$. The source's range for $g^p$ is printed as $[-0.01,0.01]$, which means each coordinate lies in that interval, as in Lemma 4.4.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.2, Lemma 4.3 (p. 26)

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem lemma_4_3 (N : ℕ) (hN : 0 < N) (Γ : ℝ) (hΓ : 0 < Γ)
    (A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ)
    (hA : ∀ q i, 0.4 ≤ A q i ∧ A q i ≤ 0.6) (hg : ∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01)
    (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    1 / 3 ≤ mesaMax N Γ A g x ∧ mesaMax N Γ A g x ≤ 2 / 3 := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
