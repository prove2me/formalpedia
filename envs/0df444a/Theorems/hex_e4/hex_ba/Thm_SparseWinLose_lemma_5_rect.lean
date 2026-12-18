-- Prove2me | Theorems.hex_e4.hex_ba.Thm_SparseWinLose_lemma_5_rect
-- name    : SparseWinLose.lemma_5_rect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:22:35.473486+00:00
-- url     : https://prove2.me/theorems/e4ba51f4-2dad-503e-828d-f0f051886566
-- title:
--   Lemma 5 (rectangular, one-sided)
-- statement:
--   Lemma 5 for rectangular matrices, with a hypothesis on $A$ only.
--
--   Let $A$ be an $n\times m$ matrix whose columns and rows follow the pattern of Definition 5.2: entries in $\{0,1,2,8\}$, at most three non-zero entries per row and per column, and the column and row shapes of that definition. Suppose the columns of $A$ that contain the value $8$ are exactly its first $k$ columns. Then the matrix $A'$ of the type one single column simulation with $K=8$,
--
--   $$
--   A' = \mathrm{simA}_{8,k}(A) \in \mathbb R^{(2k+n)\times(3k+(m-k))},
--   $$
--
--   satisfies the column and row patterns of a stage 1 game (Definition 6.1). Every column of $A'$ has at most three non-zero entries in $\{1,2\}$ with at most one $2$, or a single $4$ and at most three $1$s. Every row has at most three $1$s, or a single $2$ and at most one $1$, or exactly two $4$s.
--
--   The paper states Lemma 5 for the $n\times n$ games of Definition 5.2. Applying the simulation to the column player after a transpose requires the same statement for $m\times n$ matrices, and the conclusion depends only on $A$; this version records exactly that.
--
--   **Formalization Note** `Re52Side A` is the $A$-side of Definition 5.2 and `Stage1Side` the $A$-side of Definition 6.1, both in `Definitions.Def_SparseWinLose_GameClasses`; the case $n=0$ is included (then $k=0$ and $A'$ has no rows).
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 5, p. 16 (PDF 18), generalized from n x n to n x m

import Mathlib
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose

theorem lemma_5_rect (n m k : ℕ) (A : Fin n → Fin m → ℝ) (hA : Re52Side A)
    (hk : TypeOne.KColsFirst 8 k A) :
    Stage1Side (TypeOne.simA 8 k A) := by sorry

end SparseWinLose
