-- Prove2me | Theorems.hex_f1.hex_c9.Thm_WangZeng2026_lower_construction
-- name    : WangZeng2026.lower_construction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:25:09.339339+00:00
-- url     : https://prove2.me/theorems/f1c98933-29fa-5fad-8e3b-e58e8501968a
-- title:
--   Theorem 7: for k >= 3, g >= 2 a digraph of girth g and out-degree k + min(g,k-1) - 1 where every cycle meets every subdigraph of minimum out-degree k
-- statement:
--   For k >= 3 and g >= 2 there is a loopless digraph of directed girth exactly g in which every vertex has out-degree k + min(g, k-1) - 1, and every directed cycle meets every nonempty set H with δ+(D[H]) >= k.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Theorem 7

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem lower_construction (k g : ℕ) (hk : 3 ≤ k) (hg : 2 ≤ g) :
    ∃ (n : ℕ) (D : Fin n → Fin n → Prop) (_ : DecidableRel D),
      Loopless D ∧ Girth D g ∧ (∀ v, outIn D v univ = k + min g (k - 1) - 1) ∧
      ∀ (h : ℕ) (f : Fin h → Fin n) (H : Finset (Fin n)), IsCycle D h f → H.Nonempty →
        MinOutGE D H k → ∃ i, f i ∈ H := by
  sorry

end WangZeng2026
