-- Prove2me | Theorems.hex_0b.hex_bc.Thm_TropicalLA_le_tmul
-- name    : TropicalLA.le_tmul
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T10:59:21.081032+00:00
-- url     : https://prove2.me/theorems/0bbc807b-b25a-4ece-9761-d51dd7845616
-- title:
--   Le tmul
-- statement:
--   Formal statement of `TropicalLA.le_tmul` from the Aether Catalog (Algebra). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem TropicalLA.le_tmul(A B : Matrix ι ι ℝ) (i j k : ι) : A i k + B k j ≤ tmul A B i j := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/TropicalLinearAlgebra/TropicalMatrix.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/TropicalLinearAlgebra/TropicalMatrix.lean#L32

-- Thm stub generated from Algebra/TropicalLinearAlgebra/TropicalMatrix.lean
import Mathlib
import Definitions.hex_a2.hex_8e.Def_Algebra_TropicalLinearAlgebra_MaxPlusSemiring
import Definitions.hex_c8.hex_3e.Def_Algebra_TropicalLinearAlgebra_TropicalMatrix
/-
# Tropical (max-plus) matrices with finite entries

For matrices with entries in `ℝ` (i.e. no `-∞` entries) tropical multiplication is

  `(A ⊗ B) i j = max_k (A i k + B k j)`,

implemented with `Finset.sup'`.  We prove

* `tmul_assoc` : tropical matrix multiplication is associative (a hands-on proof,
  independent of the semiring instance);
* `tmul_embed`  : this operation agrees with multiplication in `Matrix ι ι (MaxPlus ℝ)`,
  so the two developments are coherent;
* `tpow_isGreatest` : **max-plus powers compute optimal paths** — the `(i,j)` entry of
  `A^{⊗(m+1)}` is the maximal weight of a length-`(m+1)` walk from `i` to `j`
  (the algebraic form of the Bellman dynamic-programming principle).
-/

open TropicalLA

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem TropicalLA.le_tmul(A B : Matrix ι ι ℝ) (i j k : ι) : A i k + B k j ≤ tmul A B i j := by sorry
