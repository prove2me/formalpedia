-- Prove2me | Theorems.hex_f7.hex_13.Thm_TriangleMagic_theorem_10
-- name    : TriangleMagic.theorem_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:58.808773+00:00
-- url     : https://prove2.me/theorems/f7134e0f-af2b-5d84-afa0-9d1a721640bf
-- title:
--   Theorem 10: every $n$-qubit state of purity below $1/(d-1/d)$, $d=2^n$, is a mixture of stabilizer states
-- statement:
--   **Theorem 10.** Let $n\ge1$ and $d=2^n$. Every $n$-qubit density matrix $\rho$ with $\mathrm{Tr}\rho^2<\frac1{d-1/d}$ is a mixture of stabilizer states ($\rho\in\mathrm{STAB}_n$).
--
--   Differences from the source:
--   - reading: "a $d$-dimensional state" → an $n$-qubit state with $d=2^n$, $n\ge1$; reason: stabilizer states are defined for qubits and the proof uses the $n$-qubit Pauli basis; $n\ge1$ makes $d-1/d>0$
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 10, p. 13

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 10** (arXiv:2512.16777v2, p. 13). An `n`-qubit state (`d = 2ⁿ`) with purity lower than
`1/(d − 1/d)` is a mixture of stabilizer states. -/
theorem theorem_10 (n : ℕ) (hn : 1 ≤ n) (ρ : Mat n) (hρ : IsDensity ρ)
    (hp : purity ρ < 1 / ((2 : ℝ) ^ n - 1 / (2 : ℝ) ^ n)) :
    ρ ∈ (STAB : Set (Mat n)) := by sorry

end TriangleMagic
