-- Prove2me | Theorems.hex_e5.hex_85.Thm_IntrinsicCutCost_lemma_3_2
-- name    : IntrinsicCutCost.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:27.530557+00:00
-- url     : https://prove2.me/theorems/e585f01a-071e-5b1d-af44-3569bc40a2c3
-- title:
--   Lemma 3.2: rank formula $\chi_U(S)=\operatorname{rank}H_U+\operatorname{rank}H_{U^c}-\operatorname{rank}H$
-- statement:
--   Let $H$ be a binary matrix with $2n$ columns, one X column and one Z column for every data qubit, and with row space $S$ (dependent rows allowed). Let $H_U$ keep both columns of every qubit in $U$ and $H_{U^c}$ the remaining columns. Then, with all ranks over $\mathbb F_2$,
--
--   $$
--   \chi_U(S)=\operatorname{rank}(H_U)+\operatorname{rank}(H_{U^c})-\operatorname{rank}(H).
--   $$
--
--   Three binary eliminations therefore evaluate the intrinsic cut cost of a specified cut from any check matrix, with no search over generating sets.
--
--   Differences from the source:
--   - generalization: H a binary symplectic check matrix (commuting rows) → H any binary matrix with an X and a Z column per qubit; reason: the identity is rank-nullity for the restriction maps and does not use commutation
--   - encoding: χ_U(S) as a natural number → the identity is stated in ℤ; reason: the right-hand side is a difference of ranks
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Lemma 3.2, eq. (3.2), p. 14; proof eqs. (A.2)-(A.3), p. 34

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

namespace IntrinsicCutCost

open Matrix

/-- Lemma 3.2 (arXiv:2609.39705v2, p. 14, eq. (3.2)): for every binary symplectic check matrix
`H` (rows indexed by `Fin m`, columns by qubit × {X, Z}; dependent rows allowed) with row space
`S`, `χ_U(S) = rank H_U + rank H_{Uᶜ} − rank H`, where `H_U` keeps both the X and the Z column
of every qubit of `U`. -/
theorem lemma_3_2 {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
    (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (U : Finset D) :
    (chi (Submodule.span (ZMod 2) (Set.range H)) (U : Set D) : ℤ) =
      ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1)).rank : ℤ) +
        ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1)).rank : ℤ) -
        (H.rank : ℤ) := by sorry

end IntrinsicCutCost
