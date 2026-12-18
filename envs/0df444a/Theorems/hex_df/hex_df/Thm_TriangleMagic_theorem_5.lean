-- Prove2me | Theorems.hex_df.hex_df.Thm_TriangleMagic_theorem_5
-- name    : TriangleMagic.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:42.70421+00:00
-- url     : https://prove2.me/theorems/dfdfbf9d-ba1d-5d79-8fa1-7b9ee2bb8c6a
-- title:
--   Theorem 5: for every $n\ge1$ there are $n$-qubit magic states with purity arbitrarily close to $1/(2^n-1/2)$
-- statement:
--   **Theorem 5.** For every number of qubits $n\ge1$, with $d=2^n$, and every $\varepsilon>0$ there is an $n$-qubit magic state $\rho$ (a density matrix outside $\mathrm{STAB}_n$) with $\big|\mathrm{Tr}\rho^2-\frac1{d-1/2}\big|<\varepsilon$.
--
--   Differences from the source:
--   - reading: "There exists a multi-qubit magic state with purity arbitrarily close to $1/(d-1/2)$" → for every $n\ge1$ and every $\varepsilon>0$ some $n$-qubit magic state has purity within $\varepsilon$ of $1/(2^n-1/2)$; reason: the construction (C1) works for every $n$ (at $n=1$ it is the octahedron facet centre); stating it for each $n$ is the claim for every dimension $d=2^n$
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 5, p. 4

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 5** (arXiv:2512.16777v2, p. 4). For every number of qubits `n ≥ 1` (`d = 2ⁿ`) there
are magic states with purity arbitrarily close to `1/(d − 1/2)`. -/
theorem theorem_5 (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧
      |purity ρ - 1 / ((2 : ℝ) ^ n - 1 / 2)| < ε := by sorry

end TriangleMagic
