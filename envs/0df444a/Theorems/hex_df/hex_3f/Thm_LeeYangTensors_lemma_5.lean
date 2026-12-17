-- Prove2me | Theorems.hex_df.hex_3f.Thm_LeeYangTensors_lemma_5
-- name    : LeeYangTensors.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:04.517922+00:00
-- url     : https://prove2.me/theorems/df3f899b-cd96-5abc-9371-591c33274bf1
-- title:
--   Lemma 5: real $LY(r)$ operators with $r>1$ are entrywise positive in the Pauli $X$ basis
-- statement:
--   Let $P$ be an $n$-qubit operator whose matrix elements in the standard basis are real. Suppose $P\in LY(r)$ for some $r>1$ and $\langle0^n|P|0^n\rangle>0$. Then $P$ has strictly positive matrix elements in the Pauli $X$ basis:
--
--   $$
--   \langle y|H^{\otimes n}PH^{\otimes n}|x\rangle>0\qquad\text{for all }x,y\in\{0,1\}^n,
--   $$
--
--   where $H$ is the Hadamard gate.
--
--   Thus real Lee-Yang operators with radius above one are sign-problem free after a Hadamard basis change; for Hermitian $P$ the Perron-Frobenius theorem then gives a simple top eigenvalue.
--
--   **Formalization Note** "Strictly positive" is stated as: imaginary part $0$ and real part $>0$.
--
--   Differences from the source:
--   - encoding: real matrix elements; ⟨0^n|P|0^n⟩ > 0; strictly positive elements → (P x y).im = 0; 0 < (P 0 0).re; im = 0 ∧ 0 < re of (H^{⊗n} P H^{⊗n}) y x; reason: componentwise form of 'real' and 'positive' in ℂ
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 5, p. 7

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

namespace LeeYangTensors

theorem lemma_5 {n : ℕ} (P : QubitMatrix n) (hreal : ∀ x y, (P x y).im = 0) (r : ℝ)
    (hr : 1 < r) (hLY : IsLY r (opTensor P)) (hP00 : 0 < (P 0 0).re) :
    ∀ x y, ((hadamardN n * P * hadamardN n) y x).im = 0 ∧
      0 < ((hadamardN n * P * hadamardN n) y x).re := by sorry

end LeeYangTensors
