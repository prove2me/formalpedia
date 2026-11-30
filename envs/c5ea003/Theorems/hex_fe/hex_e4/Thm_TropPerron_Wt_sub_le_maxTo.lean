-- Prove2me | Theorems.hex_fe.hex_e4.Thm_TropPerron_Wt_sub_le_maxTo
-- name    : TropPerron.Wt_sub_le_maxTo
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T04:54:33.315425+00:00
-- url     : https://prove2.me/theorems/fee4e2eb-3e67-488e-b3cc-f7a694210010
-- title:
--   Cycle removal.
-- statement:
--   **Cycle removal.**  After the shift by the maximal cycle mean, no walk beats the
--   best walk of length at most `n`.
--
--   ```lean
--   theorem TropPerron.Wt_sub_le_maxTo(hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
--       ∀ k : ℕ, 1 ≤ k →
--         Wt hn M k i j - k * lam hn M ≤
--           (Finset.Icc 1 n).sup' (icc_nonempty hn) (fun l => Wt hn M l i j - l * lam hn M) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Speculative/AutoResearch/TropicalPerronCore.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Speculative/AutoResearch/TropicalPerronCore.lean#L182

-- Thm stub generated from Speculative/AutoResearch/TropicalPerronCore.lean
import Mathlib
import Definitions.hex_92.hex_e6.Def_Speculative_AutoResearch_TropicalPerronCore

/-!
# Cuninghame-Green construction: the core of the tropical Perron-Frobenius theorem

This file supplies the combinatorial core needed to prove that every finite real
matrix has a max-plus eigenvector (`Speculative.AutoResearch.PerronTheorem`).

The classical construction is carried out here in an elementary, walk-based form:

* `wt M f k` is the weight of the length-`k` walk `f 0 → f 1 → ⋯ → f k`;
* `Wt hn M k i j` is the maximal weight of a length-`k` walk from `i` to `j`
  (defined by the tropical recursion `Wt (k+2) i j = max_l (M i l + Wt (k+1) l j)`);
* `wt_le_Wt` and `exists_wt_eq_Wt` identify `Wt` with the maximum over walks;
* `lam hn M` is the **maximal cycle mean** over closed walks of length at most `n`;
* `wt_splice` removes a closed sub-walk from a walk, and
  `Wt_sub_le_maxTo` (proved by strong induction, using the pigeonhole principle to
  locate a repeated vertex) shows that in the shifted matrix `M - lam` no walk beats
  the best walk of length at most `n`;
* `exists_eigen_potential` then produces the eigenvector: the potential
  `v i = max_{1 ≤ l ≤ n} (Wt l i i₀ - l * lam)`, taken relative to a critical node
  `i₀`, satisfies `max_j (M i j + v j) = lam + v i`.

Nothing here uses `sorry`, `native_decide`, or any new axiom.
-/

open Finset

open TropPerron

variable {n : ℕ}

/-! ### Walks and their weights -/








/-! ### Removing a closed sub-walk -/


/-! ### The maximal cycle mean -/

theorem TropPerron.Wt_sub_le_maxTo(hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ∀ k : ℕ, 1 ≤ k →
      Wt hn M k i j - k * lam hn M ≤
        (Finset.Icc 1 n).sup' (icc_nonempty hn) (fun l => Wt hn M l i j - l * lam hn M) := by sorry
