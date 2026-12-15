-- Prove2me | Theorems.hex_e7.hex_3e.Thm_DepthOneCSS_lemma_1_disjoint
-- name    : DepthOneCSS.lemma_1_disjoint
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:49.137271+00:00
-- url     : https://prove2.me/theorems/e73e61b3-37c2-5076-acd5-4dfbb3381c7a
-- title:
--   Disjoint copies — the supports $L'_j$ can be chosen disjoint iff each seed qubit lies in at most as many $L_j$ as $F_i$ has private qubits
-- statement:
--   For sets $L_j$ of seed qubits, choices of $L'_j$ (each $i\in L_j$ replaced by a qubit of $F_i$ lying in no other set, chosen independently for each $j$) with the $L'_j$ pairwise disjoint exist exactly when every seed qubit $i$ lies in at most as many of the sets $L_j$ as $F_i$ has qubits in no other set. For disjoint sets this number is $|F_i|$ (every qubit of $F_i$ lies in no other set).
--
--   Differences from the source:
--   - encoding: the family of sets L_j → L : Fin n → Finset σ and choices c j : σ → σ ⊕ κ, L'_j = image of L_j; reason: finite families indexed by Fin n
-- source:
--   arXiv:2610.06730v1, Disjoint copies (Appendix A 5, PDF 17), p. 17

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Disjoint copies (Appendix A 5, p. 17; Sec. IV D, p. 8). For sets `L_j` of seed qubits, the
supports `L'_j` of Lemma 1 (each `i ∈ L_j` replaced by a qubit of `F_i` in no other set, chosen
independently for each `j`) can be chosen pairwise disjoint exactly when each seed qubit `i` lies
in at most as many of the sets `L_j` as `F_i` has qubits in no other set; for disjoint sets this
number is `|F_i|`. -/
theorem lemma_1_disjoint {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (M : Matrix σ κ (ZMod 2)) {n : ℕ} (L : Fin n → Finset σ) :
    ((∃ c : Fin n → σ → σ ⊕ κ, (∀ j, ∀ i ∈ L j, c j i ∈ privateQubits M i) ∧
        ∀ j j', j ≠ j' → Disjoint ((L j).image (c j)) ((L j').image (c j'))) ↔
      ∀ i, (univ.filter fun j => i ∈ L j).card ≤ (privateQubits M i).card) ∧
    (SetsDisjoint M → ∀ i, privateQubits M i = setF M i) := by sorry

end DepthOneCSS
