-- Prove2me | Theorems.hex_ff.hex_c6.Thm_WernerNondistill_theorem_4_2
-- name    : WernerNondistill.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:21.355011+00:00
-- url     : https://prove2.me/theorems/ffc6b6eb-b372-5000-b40b-482df4ec2f92
-- title:
--   Theorem 4.2 — double-skew Ky Fan bound $s_1(K)^2+s_2(K)^2\le\frac12\|K\|_2^2$, sharp
-- statement:
--   Let $U,V$ be finite-dimensional and $K\in\mathrm{Alt}(U)\otimes\mathrm{Alt}(V)\subseteq L(U\otimes V)$. Then
--   $$s_1(K)^2+s_2(K)^2\le\tfrac12\|K\|_2^2\qquad(44),$$
--   and for every orthonormal pair $f_1,f_2\in U\otimes V$, $\|Kf_1\|^2+\|Kf_2\|^2\le\frac12\|K\|_2^2$ (45). If $\dim U,\dim V\ge2$, the constant $\frac12$ is sharp: some nonzero $K\in\mathrm{Alt}(U)\otimes\mathrm{Alt}(V)$ has $s_1(K)^2+s_2(K)^2=\frac12\|K\|_2^2$.
--
--   Differences from the source:
--   - reading: the constant 1/2 is sharp → a nonzero K ∈ Alt(U) ⊗ Alt(V) attains equality in (44); reason: the proof's example K = L ⊗ L; by homogeneity, equality at a nonzero K is the same as no constant c < 1/2 working
--   - encoding: Alt(U) ⊗ Alt(V) → complex span of Kronecker products A ⊗ B with Aᵀ = −A, Bᵀ = −B (plain transpose); reason: the algebraic tensor product of the two subspaces inside L(U ⊗ V)
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Theorem 4.2, p. 8

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Theorem 4.2, p. 8: "(Double-skew Ky Fan bound). If `K ∈ Alt(U) ⊗ Alt(V) ⊆ L(U ⊗ V)`,
then `s1(K)² + s2(K)² ≤ ½ ‖K‖₂²` (44). Consequently, for every orthonormal pair
`f1, f2 ∈ U ⊗ V`, `‖Kf1‖² + ‖Kf2‖² ≤ ½ ‖K‖₂²` (45). If `dim U, dim V ≥ 2`, the constant `1/2` is
sharp."

"Sharp" is read as attainment by a nonzero `K` (the proof's `L ⊗ L`).
-/

open Matrix

namespace WernerNondistill

/-- **Theorem 4.2** (double-skew Ky Fan bound). For `K ∈ Alt(U) ⊗ Alt(V)`:
`s1(K)² + s2(K)² ≤ ½‖K‖₂²` and `‖Kf1‖² + ‖Kf2‖² ≤ ½‖K‖₂²` for every orthonormal pair `f1, f2`;
if `dim U, dim V ≥ 2`, a nonzero `K ∈ Alt(U) ⊗ Alt(V)` attains equality in (44). -/
theorem theorem_4_2 {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] :
    (∀ K ∈ altTensor U V,
      kyFan2Sq K ≤ 1 / 2 * frobSq K ∧
      ∀ f1 f2 : U × V → ℂ, star f1 ⬝ᵥ f1 = 1 → star f2 ⬝ᵥ f2 = 1 → star f1 ⬝ᵥ f2 = 0 →
        vecNormSq (K *ᵥ f1) + vecNormSq (K *ᵥ f2) ≤ 1 / 2 * frobSq K) ∧
    (2 ≤ Fintype.card U → 2 ≤ Fintype.card V →
      ∃ K ∈ altTensor U V, K ≠ 0 ∧ kyFan2Sq K = 1 / 2 * frobSq K) := by sorry

end WernerNondistill
