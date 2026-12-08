-- Prove2me | Theorems.hex_f7.hex_fb.Thm_QCloneFan_eq_119
-- name    : QCloneFan.eq_119
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:28.175706+00:00
-- url     : https://prove2.me/theorems/f7fbadf3-7248-5719-b0aa-fc186a6da960
-- title:
--   Eq. (119) — the 2 → 3 mixed-state cloner outputs (5/6)ρ + I/12 on every qubit
-- statement:
--   The `2 → 3` transformation (119), extended linearly from `|2,0⟩, |1,1⟩, |0,2⟩, |1,1~⟩` to the two-qubit space, is an isometry, and for every qubit density matrix `ρ` every single-qubit reduction of its output on `ρ ⊗ ρ` (ancilla traced out) is `(5/6)ρ + I/12`.
--
--   Differences from the source:
--   - reading: components of |m,n~⟩ multiplied by successive powers of ω → powers taken in increasing binary order of the components (first qubit most significant); reason: the order of the example |2,1~⟩ = (|001⟩ + ω|010⟩ + ω²|100⟩)/√3 (p. 28)
--   - reading: the transformation (119) of a cloning machine → linear extension to the two-qubit space, an isometry (stated as a clause); reason: a cloning transformation is unitary on its input space; checked
--   - encoding: "the output single copy reduced density matrix" → every one of the three single-qubit reductions; reason: all three equal (5/6)ρ + I/12
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.F, Eq. (119), p. 29

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.F, Eq. (119)** (arXiv:1301.2956v4, p. 29; Fan et al.). The `2 → 3` transformation
(119), extended linearly from `|2,0⟩, |1,1⟩, |0,2⟩, |1,1~⟩` to the two-qubit space, is an isometry,
and for every qubit density matrix `ρ` every single-qubit reduction of its output on `ρ ⊗ ρ`
(ancilla traced out) is `(5/6)ρ + I/12`. -/
theorem eq_119 (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    cloner119ᴴ * cloner119 = 1 ∧
    ∀ i : Fin 3, siteReduce i (QAlgorithms.traceRight (cloner119 * (ρ ⊗ₖ ρ) * cloner119ᴴ)) =
      (5 / 6 : ℂ) • ρ + (1 / 12 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by sorry

end QCloneFan
