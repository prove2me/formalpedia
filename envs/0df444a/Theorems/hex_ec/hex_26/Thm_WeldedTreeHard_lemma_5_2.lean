-- Prove2me | Theorems.hex_ec.hex_26.Thm_WeldedTreeHard_lemma_5_2
-- name    : WeldedTreeHard.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:33.712013+00:00
-- url     : https://prove2.me/theorems/ec265ab3-cfe7-540f-8410-381177e37101
-- title:
--   Lemma 5.2 — ‖(S − S_∘)|ψ⟩‖ = O(2^{−n/4})‖|ψ⟩‖ for every |ψ⟩ ∈ R
-- statement:
--   There is an absolute constant $C>0$ such that for every even $n$, every welded tree with a proper coloring and every $|\psi\rangle\in R=\mathrm{Span}\{|c,\nu\rangle:|H^\nu_c|>0\}$: $\|(S-S_\circ)|\psi\rangle\|\le C\,2^{-n/4}\||\psi\rangle\|$, with $S=cpWT\cdot SWAP\cdot cpWT$.
--
--   Differences from the source:
--   - reading: O(2^{−n/4}) → one absolute constant C > 0 chosen before n, the instance, q (or t, m), the algorithm, its workspace and its output map; reason: the standard meaning of O(·); the proof uses only absolute constants (planning brief, standing assumption)
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 5.2, p. 47

import Mathlib
import Definitions.hex_6d.hex_fe.Def_WeldedTreeHard_Walk

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Lemma 5.2** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 5.2, p. 47). For every `|ψ⟩ ∈ R`,
`‖(S − S_∘)|ψ⟩‖ = O(2^{−n/4}) ‖|ψ⟩‖`.

**Formalization Note.** `O(·)` is one absolute constant `C > 0` chosen before `n`, the welded tree and `ψ`;
`S = cpWT · SWAP · cpWT`, `S_∘` and `R = Span{|c, ν⟩ : |H^ν_c| > 0}` as on p. 47 (`l = n/2`). `n` even, any
valid welded tree. -/
theorem lemma_5_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Even n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ ψ ∈ walkSpace (n / 2) G,
        ‖shiftS (n / 2) G ψ - shiftCirc (n / 2) G ψ‖ ≤ C * (2 : ℝ) ^ (-(n : ℝ) / 4) * ‖ψ‖ := by sorry

end WeldedTreeHard
