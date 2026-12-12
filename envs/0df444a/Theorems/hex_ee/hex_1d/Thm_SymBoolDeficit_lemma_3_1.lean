-- Prove2me | Theorems.hex_ee.hex_1d.Thm_SymBoolDeficit_lemma_3_1
-- name    : SymBoolDeficit.lemma_3_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T18:36:23.394248+00:00
-- url     : https://prove2.me/theorems/ee1d9764-42ca-5eee-a207-0785f38e177d
-- title:
--   Lemma 3.1 (Degree and moments)
-- statement:
--   **Lemma.** (i) For every Boolean profile $F$ on $\{0,\ldots,n\}$, the exact real degree of the symmetric function $x\mapsto F(|x|)$ on $\{0,1\}^n$ (the degree of its unique multilinear representation) equals $\deg q_F$.
--
--   (ii) Let $N\ge0$ be an integer, $G$ real data on $\{0,\ldots,N\}$, and $q_G$ the polynomial of degree at most $N$ interpolating $G$. For integers $j\ge0$ put
--   $$m_j(G)=\sum_{x=0}^N(-1)^x\binom Nx\,x^j\,G(x)$$
--   (with $0^0=1$). For every integer $0\le r\le N+1$,
--   $$m_j(G)=0\ \text{ for all }0\le j<r\quad\Longleftrightarrow\quad \deg q_G<N+1-r,$$
--   where $\deg0=-\infty$.
--
--   Part (i) is the symmetrization reduction of Minsky–Papert; part (ii) is the finite-difference characterization of the degree used for every polynomial test in the paper.
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 3.2, Lemma 3.1

import Mathlib
import Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile
import Definitions.hex_aa.hex_cc.Def_SymBoolDeficit_Cube
open Polynomial

namespace SymBoolDeficit
theorem lemma_3_1 :
    (∀ (n : ℕ) (F : Profile n), exactRealDegree (onCube F) = degree F) ∧
    (∀ (N : ℕ) (G : Fin (N + 1) → ℝ) (r : ℕ), r ≤ N + 1 →
      ((∀ j : ℕ, j < r →
          ∑ x : Fin (N + 1), (-1 : ℝ) ^ (x : ℕ) * (N.choose x : ℝ) * (x : ℝ) ^ j * G x = 0) ↔
        (gridInterpolant G).degree < ((N + 1 - r : ℕ) : WithBot ℕ))) := by sorry
end SymBoolDeficit
