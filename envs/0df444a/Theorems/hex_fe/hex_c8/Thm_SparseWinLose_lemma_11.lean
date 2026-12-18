-- Prove2me | Theorems.hex_fe.hex_c8.Thm_SparseWinLose_lemma_11
-- name    : SparseWinLose.lemma_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:46:39.452753+00:00
-- url     : https://prove2.me/theorems/fec8d87d-2457-534c-ab94-652ca11ed075
-- title:
--   Lemma 11: type two simulation, $B'^\top$ is $B^\top$ plus rows and columns with one 1 (corrected: $B^\top$ for $B$)
-- statement:
--   For every $n\times m$ matrix $B$ and every $k\le m$, the matrix $B'$ of the type two single column simulation differs from $B$ only by inserted rows and columns (order-preserving), each $\{0,1\}$-valued with exactly one 1. Equivalently, $(B')^\top$ differs from $B^\top$ only by the addition of rows and columns that contain one 1.
--
--   Differences from the source:
--   - correction: "(B′)ᵀ differs from B" → $(B')^\top$ differs from $B^\top$; reason: typo, as in Lemma 9; Lemma 6 states the same claim with $B^\top$
--   - encoding: $(B')^\top$ versus $B^\top$ → $B'$ versus $B$, with order-preserving row and column embeddings on which $B'$ agrees with $B$; reason: adding rows and columns to $B^\top$ is adding columns and rows to $B$
--   - generalization: §6.3's input class and column order → every real $B$ and every $k\le m$; reason: the shape of $B'$ does not depend on $A$ or on the values of $B$; the paper's inputs are a special case
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 11, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_83.hex_b9.Def_SparseWinLose_SimCommon
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 11** (arXiv:2602.18380v2, Lemma 11, p. 19 (PDF 21)), corrected: "(B′)ᵀ differs from B only
in the addition of rows and columns that contain one 1."

For every `n × m` matrix `B` and `k ≤ m`, `B′ = TypeTwo.simB k B` is `B` with rows and columns
inserted (order-preserving), each inserted row and column being `{0, 1}`-valued with exactly one 1
(`ExtendsBy (· = 1)`).

**Formalization Note**
* Correction (typo): printed "(B′)ᵀ differs from B"; as in Lemma 6, `Bᵀ` is meant. The statement is
  on `B` and `B′` (adding rows and columns to `Bᵀ` is adding columns and rows to `B`).
* Generalization: it holds for every real `B` and every `k ≤ m`, without the stage 3 class and the
  column order of §6.3. -/
theorem lemma_11 (n m k : ℕ) (B : Fin n → Fin m → ℝ) (hk : k ≤ m) :
    ExtendsBy (· = 1) B (TypeTwo.simB k B) := by sorry

end SparseWinLose
