-- Prove2me | Theorems.hex_fa.hex_45.Thm_SparseWinLose_Chain_sortD
-- name    : SparseWinLose.Chain.sortD
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:46.336675+00:00
-- url     : https://prove2.me/theorems/fa455d04-5174-5bb2-a147-d1546dba861b
-- title:
--   Arranging rows with two $2$s for the dual column simulation is a reduction
-- statement:
--   The ordering assumption of the dual column simulation is a polynomial-time reduction.
--
--   Let $q$ be a side pattern for the column player which is invariant under permuting the rows and the columns of $B^{\top}$, and let $\varepsilon$ be an approximation function. Then finding an $\varepsilon$-WSNE of a game $(A,B)$ in the class $\mathrm{Gm}(\mathrm{Side}_2,q)$ reduces in polynomial time to finding an $\varepsilon$-WSNE of a game $(A,B)$ in the same class which in addition satisfies the arrangement of Section 6.2: there is $k$ with
--
--   1. $k\le n$ and $2k\le m$;
--   2. row $i$ of $A$ contains exactly two $2$s if and only if $i<k$;
--   3. for every $i<k$, $A_{i,2i}=A_{i,2i+1}=2$.
--
--   The reduction applies one row permutation and one column permutation to both matrices. Rows of $A$ with exactly two $2$s come first. Then, for the $i$-th such row, the two columns holding its $2$s are placed at positions $2i$ and $2i+1$, and the remaining columns follow. This uses that every column of a $\mathrm{Side}_2$ matrix contains at most one $2$, so the columns holding these $2$s are pairwise distinct. A WSNE of the permuted game is mapped back by applying the inverse permutations to the two strategies.
--
--   Section 6.2 of the paper states that these properties "can easily be ensured by reordering the rows and columns of A"; this theorem shows that the reordering costs only a polynomial-time reduction.
--
--   **Formalization Note** $\mathrm{GameWSNE}$, $\mathrm{Gm}$ and $\mathrm{Side}_2$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; the arrangement is `Dual.TwoTwosFirst k A` of `Definitions.Def_SparseWinLose_DualSim`.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.2, p. 16 (PDF 18): "We assume, without loss of generality, that each row in I appears before each row not in I. ... We also assume that each row i ∈ I has its two 2s in columns 2i and 2i + 1. These properties can easily be ensured by reordering the rows and columns of A."

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem sortD (q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop)
    (hq : ∀ (n m : ℕ) (M : Fin n → Fin m → ℝ) (σ : Fin n ≃ Fin n) (τ : Fin m ≃ Fin m), q n m M →
      q n m (fun i j => M (σ i) (τ j)))
    (ε : ℕ → ℝ) :
    CardinalMatching.SearchReduces (GameWSNE (Gm Side2 q) ε)
      (GameWSNE (Gm (fun n m A => Side2 n m A ∧ ∃ k, Dual.TwoTwosFirst k A) q) ε) := by sorry

end SparseWinLose.Chain
