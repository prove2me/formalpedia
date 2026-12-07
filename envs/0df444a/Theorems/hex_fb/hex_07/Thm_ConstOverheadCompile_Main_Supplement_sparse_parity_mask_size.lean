-- Prove2me | Theorems.hex_fb.hex_07.Thm_ConstOverheadCompile_Main_Supplement_sparse_parity_mask_size
-- name    : ConstOverheadCompile.Main.Supplement.sparse_parity_mask_size
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:25:28.235194+00:00
-- url     : https://prove2.me/theorems/fb07a5dd-c66f-5543-8a84-8a63171fb522
-- title:
--   Sparse scatter — size-only parity mask
-- statement:
--   A size-only sparse scatter circuit. Given $q$ binary indices into $2^h$ positions, output their multiplicity vector modulo two: the bit at position $j$ is $\bigoplus_{k=1}^q [i_k=j]$. There are absolute positive integers $C,d$ such that the circuit has at most $C(2^h+qh^d)$ gates for all $h\ge1$ and $q\ge0$. It uses the data-plus-query input encoding of the parity multiselection theorem; its outputs are required to be independent of the data bits. This is a useful intermediate target for an independent proof via sparse expander compaction, sorting and backward routing of block masks.
-- source:
--   Supporting lemma for weaker Holmgren–Rothblum parity multiselection, using lossless-expander compaction and sorting. See https://doi.org/10.4230/LIPIcs.CCC.2024.11 Sections 5–7.

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms ConstOverheadCompile.Main
open AppendixModels in
theorem sparse_parity_mask_size :
    ∃ C d : ℕ, 0 < C ∧ 1 ≤ d ∧ ∀ h q : ℕ, 1 ≤ h →
      ∃ c : BoolCircuit (2 ^ h + q * Nat.clog 2 (2 ^ h)) (2 ^ h),
        c.size ≤ C * (2 ^ h + q * h ^ d) ∧
        ∀ (x : Qubits (2 ^ h)) (i : Fin q → Fin (2 ^ h)) (j : Fin (2 ^ h)),
          (if c.eval (selectInput x i) j then (1 : ZMod 2) else 0) =
            ∑ k : Fin q, if i k = j then (1 : ZMod 2) else 0 := by sorry
end ConstOverheadCompile.Main.Supplement
