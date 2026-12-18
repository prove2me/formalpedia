-- Prove2me | Theorems.hex_f1.hex_24.Thm_IntersubjGPT_qubit_four_outcome_example
-- name    : IntersubjGPT.qubit_four_outcome_example
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:56.129139+00:00
-- url     : https://prove2.me/theorems/f1244723-58ee-564f-adb8-c0a8163aa126
-- title:
--   p. 3 — the qubit POVM (½|0⟩⟨0|, ½|1⟩⟨1|, ½|+⟩⟨+|, ½|−⟩⟨−|) is intersubjective but not a PVM
-- statement:
--   On the qubit $\mathbb C^2$, the four-outcome POVM
--   $$A=\Big(\tfrac12|0\rangle\langle0|,\ \tfrac12|1\rangle\langle1|,\ \tfrac12|+\rangle\langle+|,\ \tfrac12|-\rangle\langle-|\Big)$$
--   is a POVM, its distinct elements have pairwise trivially intersecting supports (condition (3) of Theorem 2), it is intersubjective, and it is not a PVM.
--
--   Hence intersubjectivity alone does not characterize PVMs.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source:
--   - reading: 'satisfies the condition of Theorem 2 ... intersubjectivity alone does not completely characterize PVMs' → four conclusions: A is a POVM, condition (3) holds, A is intersubjective, A is not a PVM; reason: the sentence's claim made explicit; intersubjectivity is the conclusion Theorem 2 draws from (3)
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, qubit four-outcome example after Theorem 2, p. 3

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- p. 3 (after Theorem 2). On a qubit, the POVM
`A = (½|0⟩⟨0|, ½|1⟩⟨1|, ½|+⟩⟨+|, ½|−⟩⟨−|)` satisfies condition (3) (pairwise trivially
intersecting supports), is intersubjective, and is not a PVM. -/
theorem qubit_four_outcome_example :
    let A : Fin 4 → Qubit →L[ℂ] Qubit :=
      ![((1 / 2 : ℝ) : ℂ) • ketBra ket0, ((1 / 2 : ℝ) : ℂ) • ketBra ket1,
        ((1 / 2 : ℝ) : ℂ) • ketBra ketPlus, ((1 / 2 : ℝ) : ℂ) • ketBra ketMinus]
    IsPOVM A ∧
      (∀ x x', x ≠ x' →
        LinearMap.range (A x : Qubit →ₗ[ℂ] Qubit) ⊓ LinearMap.range (A x' : Qubit →ₗ[ℂ] Qubit) = ⊥) ∧
      IsIntersubjective (qEffects Qubit) 1 A ∧ ¬ IsPVM A := by sorry

end IntersubjGPT
