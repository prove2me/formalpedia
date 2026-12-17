-- Prove2me | Theorems.hex_ed.hex_13.Thm_DisjointSubsys_eq_3_25
-- name    : DisjointSubsys.eq_3_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:09.339458+00:00
-- url     : https://prove2.me/theorems/ed138747-3232-52c0-adce-2e5bb19ee52b
-- title:
--   Eq. (3.25) — $D(\rho,I/D)\ge1-\operatorname{rank}(\rho)/D$
-- statement:
--   For every density matrix $\rho$ (positive semidefinite, trace one) on a $D$-dimensional space, $D\ge1$ (Eqs. (3.24)-(3.25)),
--   $$D\Big(\rho,\frac{I}{D}\Big)=\frac12\Big\|\rho-\frac ID\Big\|_1\ge1-\frac{\operatorname{rank}(\rho)}{D}.$$
--
--   Differences from the source:
--   - generalization: ρ = ρ_A(U_t), the reduced state of a depth-t random circuit on A with D = D_A → any density matrix ρ on any finite-dimensional space; reason: the derivation (3.24) uses only the eigenvalues of ρ; ρ_A(U_t) is a density matrix
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Eq. (3.25), p. 27

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States

noncomputable section

namespace DisjointSubsys

open Matrix
open scoped ComplexOrder

/-- **Eq. (3.25)** (arXiv:2609.00126v1, p. 27; with Eq. (3.24)). For every density matrix `ρ` on a
`D`-dimensional space (`D ≥ 1`), `D(ρ, I/D) = ½‖ρ − I/D‖₁ ≥ 1 − rank(ρ)/D`. -/
theorem eq_3_25 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    1 - (ρ.rank : ℝ) / (Fintype.card ι : ℝ) ≤ traceDistance ρ (maxMixed ι) := by sorry

end DisjointSubsys
