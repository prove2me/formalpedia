-- Prove2me | Theorems.hex_f1.hex_3e.Thm_TriangleMagic_theorem_9
-- name    : TriangleMagic.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:21.132249+00:00
-- url     : https://prove2.me/theorems/f13ea3ab-2d33-593e-936b-2c9f074dc180
-- title:
--   Theorem 9: $2^n-1/r_n$ is non-increasing, $r_n$ the infimum purity of $n$-qubit magic states
-- statement:
--   **Theorem 9.** Let $r_n$ be the infimum of the purities of $n$-qubit magic states. Then the sequence $2^n-1/r_n$ ($n\ge1$) is non-increasing: $2^m-1/r_m\le2^n-1/r_n$ whenever $1\le n\le m$. Equivalently, writing $r_n=1/(2^n-a_n)$, the sequence $(a_n)$ is non-increasing.
--
--   Differences from the source:
--   - reading: the sequence $\{2^n-1/r_n\}$ and its equivalent form $\{a_n\}$ → one inequality $2^m-1/r_m\le2^n-1/r_n$ for all $1\le n\le m$, with $r_n$ the real infimum over $n$-qubit density matrices outside $\mathrm{STAB}_n$; reason: the two formulations are the same statement ($a_n:=2^n-1/r_n$); $n\ge1$ because there are no magic states for $n=0$
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 9, p. 13

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 9** (arXiv:2512.16777v2, p. 13). With `r_n` the infimum of the purities of `n`-qubit
magic states, the sequence `2ⁿ − 1/r_n` (`n ≥ 1`) is non-increasing; equivalently, writing
`r_n = 1/(2ⁿ − a_n)`, the sequence `a_n` is non-increasing. -/
theorem theorem_9 (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    (2 : ℝ) ^ m - 1 / minMagicPurity m ≤ (2 : ℝ) ^ n - 1 / minMagicPurity n := by sorry

end TriangleMagic
