-- Prove2me | Theorems.hex_fe.hex_dc.Thm_CongruencyTU_M03_row_box_reduction
-- name    : CongruencyTU.M03.row_box_reduction
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:55.967059+00:00
-- url     : https://prove2.me/theorems/fedca546-9189-5c06-9bae-8abfd4968661
-- title:
--   Finite box reduction for feasible TU row optimization by conformal capping
-- statement:
--   For a feasible totally unimodular system Tx ≤ b with |bᵢ| ≤ W and an objective c that is either 0 or the negation of a row of T, restricting to the box |xⱼ| ≤ nW preserves feasibility and every boxed minimizer is globally optimal.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03

theorem CongruencyTU.M03.row_box_reduction {k n : ℕ} {T : Matrix (Fin k) (Fin n) ℤ}
    (ht : T.IsTotallyUnimodular) {b : Fin k → ℤ} {W : ℕ} (hw : ∀ i, |b i| ≤ (W : ℤ))
    (hf : ∃ z, T *ᵥ z ≤ b) {c : Fin n → ℤ} (hc : c = 0 ∨ ∃ i, T i = -c) :
    let U := (n : ℤ) * W
    (∃ x, T *ᵥ x ≤ b ∧ ∀ j, |x j| ≤ U) ∧
    ∀ x, (∀ y, T *ᵥ y ≤ b → (∀ j, |y j| ≤ U) → c ⬝ᵥ x ≤ c ⬝ᵥ y) →
      ∀ z, T *ᵥ z ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ z := by sorry
