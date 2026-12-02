-- Prove2me | Theorems.hex_f4.hex_ba.Thm_sudoku16_xor_any_84_cells_miss_a_legal_change
-- name    : sudoku16_xor_any_84_cells_miss_a_legal_change
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:22:51.442195+00:00
-- url     : https://prove2.me/theorems/f4ba6288-b380-59c6-8deb-8d54b3bc0bc4
-- title:
--   Every 84 cells of the 16-by-16 XOR Sudoku miss the full disagreement set of a valid alternative
-- statement:
--   For every placement of exactly 84 clues from the specified grid, a different valid completion changes cells exclusively outside that placement. The finite search covers 63 symmetry classes and supplies an alternative grid for each of the 20 clue sets that survive the necessary conditions. [Full result and grid](https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e).
-- source:
--   Exhaustive computation for the explicit XOR instance; data, checksums and construction at https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

theorem sudoku16_xor_any_84_cells_miss_a_legal_change :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      ∃ other, valid other ∧ other ≠ grid ∧ Disjoint s (Finset.univ.filter (fun p => other p ≠ grid p)) := by sorry
