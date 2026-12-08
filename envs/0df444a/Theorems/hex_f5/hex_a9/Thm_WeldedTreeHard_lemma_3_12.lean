-- Prove2me | Theorems.hex_f5.hex_a9.Thm_WeldedTreeHard_lemma_3_12
-- name    : WeldedTreeHard.lemma_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:39:13.726391+00:00
-- url     : https://prove2.me/theorems/f5a937b0-aa79-59f3-a5cb-e826fe17117d
-- title:
--   Lemma 3.12 — ‖cpWT_∘(|ψ⟩|0⟩_Z) − (cpWT|ψ⟩)|0⟩_Z‖ ≤ 4√(2/(√N/4 − t))‖ψ‖ when |L|, |C| ≤ t < √N/4
-- statement:
--   Let $n$ be even and fix a welded tree with a proper coloring. For every $t<\sqrt N/4$ and every vector $|\psi\rangle$ of $X\otimes Y\otimes L\otimes C$ supported on databases with $|L|\le t$ and $|C|\le t$: $\|cpWT_\circ(|\psi\rangle|0\rangle_Z)-(cpWT|\psi\rangle)|0\rangle_Z\|\le4\sqrt{2/(\sqrt N/4-t)}\,\||\psi\rangle\|$.
--
--   Differences from the source:
--   - reading: "an arbitrary state such that |L| ≤ t and |C| ≤ t" → any vector supported on databases with |L| ≤ t and |C| ≤ t; reason: support condition on the database register
--   - encoding: |ψ⟩ including the algorithm workspace → |ψ⟩ on the oracle registers X ⊗ Y ⊗ L ⊗ C; reason: both operators act as the identity on the workspace, so the bound with the workspace follows block by block (Lemma 2.1)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 3.12, p. 22

import Mathlib
import Definitions.hex_2e.hex_67.Def_WeldedTreeHard_Circ
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 3.12** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 3.12, p. 22). Let `|ψ⟩` be an arbitrary state
such that `|L| ≤ t` and `|C| ≤ t`. If `t < √N/4`, then
`‖cpWT_∘(|ψ⟩|0⟩_Z) − (cpWT |ψ⟩)|0⟩_Z‖ ≤ 4 √(2/(√N/4 − t)) ‖|ψ⟩‖`.

**Formalization Note.** `|ψ⟩` is any vector of `X ⊗ Y ⊗ L ⊗ C` supported on databases with `|L| ≤ t` and
`|C| = Σ_b |C_b| ≤ t`; `(·)|0⟩_Z` is the published isometry `isoZ`; every even `n` (as printed: the lemma states
no lower bound on `n`), any valid welded tree, `l = n/2`. -/
theorem lemma_3_12 (n : ℕ) (hn : Even n) (G : WeldedInstance n) (hG : G.IsValid)
    (t : ℕ) (ht : (t : ℝ) < Real.sqrt (2 ^ n) / 4) (ψ : Hil (QReg n × Db (n / 2) G))
    (hψ : ∀ p, ψ p ≠ 0 → p.2.1.size ≤ t ∧ edgeSize p.2.2 ≤ t) :
    ‖cpWTCirc (n / 2) G (isoZ (n / 2) G ψ) - isoZ (n / 2) G (cpWT (n / 2) G ψ)‖ ≤
      4 * Real.sqrt (2 / (Real.sqrt (2 ^ n) / 4 - t)) * ‖ψ‖ := by sorry

end WeldedTreeHard
