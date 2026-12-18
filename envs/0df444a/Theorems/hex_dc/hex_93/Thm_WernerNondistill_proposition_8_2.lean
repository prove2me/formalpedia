-- Prove2me | Theorems.hex_dc.hex_93.Thm_WernerNondistill_proposition_8_2
-- name    : WernerNondistill.proposition_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:14.371085+00:00
-- url     : https://prove2.me/theorems/dc933788-af88-5514-a70a-1f64de15aad0
-- title:
--   Proposition 8.2 — exact block factorization $q_k(\alpha,\bigotimes_rC_{B_r})=\prod_rq_{|B_r|}(\alpha,C_{B_r})$
-- statement:
--   Let the copies $[k]$ be split into blocks $B_1,\dots,B_m$ and $C=C_{B_1}\otimes\cdots\otimes C_{B_m}$ with $C_{B_r}\in L(\bigotimes_{i\in B_r}H_i)$. Then for every real $\alpha$
--   $$q_k(\alpha,C)=\prod_{r=1}^mq_{|B_r|}(\alpha,C_{B_r}).$$
--
--   Differences from the source:
--   - generalization: a partition {B1, …, Bm} of [k] → a block map blk : Fin k → Fin m, empty blocks allowed (their factor is a 1 × 1 scalar); reason: a partition with numbered blocks is a block map with nonempty fibres, so the statement specializes to the source
--   - encoding: q_{|Br|} on the copies of block r renumbered 1, …, |Br| → the form with the copies of the block (a subtype of Fin k) as copy index; reason: q depends only on the set of copies, not on their numbering
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Proposition 8.2, p. 14

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Proposition 8.2, p. 14: "(Exact block factorization). Let `P = {B1, …, Bm}` be a partition of
`[k]`, and suppose `C = C_{B1} ⊗ ⋯ ⊗ C_{Bm}`, `C_{Br} ∈ L(⊗_{i∈Br} Hi)` (77). Then
`q_k(α, C) = ∏_{r=1}^m q_{|Br|}(α, C_{Br})` (78)."

The partition is a block map `blk : Fin k → Fin m` (empty blocks allowed); `α ∈ ℝ` as in (15).
-/

open Matrix

namespace WernerNondistill

/-- **Proposition 8.2** (exact block factorization). For a block map `blk : [k] → [m]` and block
factors `C_{Br}`, `q_k(α, C_{B1} ⊗ ⋯ ⊗ C_{Bm}) = ∏_r q_{|Br|}(α, C_{Br})` for every real `α`. -/
theorem proposition_8_2 (k : ℕ) {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (m : ℕ) (blk : Fin k → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ)
    (α : ℝ) :
    qForm α (blockTensor blk Cb) = ∏ r : Fin m, qForm α (Cb r) := by sorry

end WernerNondistill
