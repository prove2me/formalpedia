-- Prove2me | Theorems.hex_e9.hex_87.Thm_TwoQubitBinegativity_theorem_2
-- name    : TwoQubitBinegativity.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:45.775092+00:00
-- url     : https://prove2.me/theorems/e9870d23-5819-5eec-95a1-3b6f83d20472
-- title:
--   Theorem 2 — the binegativity $|\sigma^{T_B}|^{T_B}$ of every two-qubit state is positive semidefinite
-- statement:
--   Let $\sigma$ be a two-qubit state (a trace-one positive semidefinite operator on $\mathbb C^2\otimes\mathbb C^2$) and $T_B$ the partial transpose on the second qubit. Then the binegativity is positive semidefinite:
--   $$|\sigma^{T_B}|^{T_B}\ \ge\ 0,$$
--   where $|X|=\sqrt{X^\dagger X}$ is the operator absolute value and the outer partial transpose is applied after the absolute value. Both PPT and entangled states are covered.
--
--   Differences from the source: none.
-- source:
--   S. Ishizaka, Binegativity and geometry of entangled states in two qubits, arXiv:quant-ph/0308056v3, Theorem 2, p. 4

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16

open QAlgorithms (IsDensityMatrix)
open QAlgorithms.Papers.Independent.Extend50.P16 (binegativity)

open scoped Matrix ComplexOrder

namespace TwoQubitBinegativity

/-- **Theorem 2** (arXiv:quant-ph/0308056v3, p. 4). For every two-qubit state `σ` (a positive
semidefinite `4 × 4` complex matrix of trace one on `ℂ² ⊗ ℂ²`, indexed by `Fin 2 × Fin 2`
with Alice's qubit first), the binegativity `|σ^{T_B}|^{T_B}` is positive semidefinite.

`binegativity σ = partialTranspose (√((σ^{T_B})ᴴ σ^{T_B}))`: the partial transpose on the second
(Bob's) factor, `(X^{T_B}) (a, b) (a', b') = X (a, b') (a', b)`, of the operator absolute value of
`σ^{T_B}`; the outer transpose is applied after the absolute value. No hypothesis beyond `σ`
being a state: PPT and entangled states are both covered. -/
theorem theorem_2 (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsDensityMatrix σ) :
    (binegativity σ).PosSemidef := by sorry

end TwoQubitBinegativity
