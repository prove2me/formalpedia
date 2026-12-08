-- Prove2me | Theorems.hex_ef.hex_bd.Thm_LatticeTrotter_eq3_main_result
-- name    : LatticeTrotter.eq3_main_result
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:30.065531+00:00
-- url     : https://prove2.me/theorems/efbdd0b2-4274-5503-b1b7-241717f00410
-- title:
--   Main result, Eq. (3): $\|\mathscr S_1(t)-e^{-itH}\|=O(nt^2)$ and $\|\mathscr S_{2k}(t)-e^{-itH}\|=O(nt^{2k+1})$ for lattice Hamiltonians
-- statement:
--   Let $H=\sum_{j=1}^{n-1}H_{j,j+1}$ be an $n$-qubit lattice Hamiltonian with Hermitian nearest-neighbour terms and $\max_j\|H_{j,j+1}\|\le1$, and let $\mathscr S_1(t)=e^{-itH_{\mathrm{even}}}e^{-itH_{\mathrm{odd}}}$ and $\mathscr S_{2k}$ be the even-odd product formulas (1)-(2). In the spectral norm:
--   (a) there is a constant $C$ such that $\|\mathscr S_1(t)-e^{-itH}\|\le Cnt^2$ for every $n$, every such $H$ and every $t\ge0$;
--   (b) for every $k\ge1$ there is a constant $C_k$ such that $\|\mathscr S_{2k}(t)-e^{-itH}\|\le C_knt^{2k+1}$ for every $n$, every such $H$ and every $t\ge0$.
--
--   Differences from the source:
--   - encoding: n-qubit lattice Hamiltonian H = Σ_{j=1}^{n−1} H_{j,j+1}, each H_{j,j+1} Hermitian, acting nontrivially only on qubits j, j+1, max_j ‖H_{j,j+1}‖ ≤ 1 → LatticeHam n with two-qubit terms h_j (4×4 matrices), H_{j,j+1} = embed n h_j j = I_{2^{j−1}} ⊗ h_j ⊗ I_{2^{n−j−1}} on the basis Fin n → Fin 2 (paper qubit q = coordinate q−1); IsNormalized: h_j Hermitian and ‖h_j‖ ≤ 1 for 1 ≤ j ≤ n−1; reason: an operator acting nontrivially only on qubits j, j+1 is exactly I ⊗ h ⊗ I for a two-qubit h, and ‖I ⊗ h ⊗ I‖ = ‖h‖
--   - generalization: H_odd = Σ_{k=1}^{n/2} H_{2k−1,2k}, H_even = Σ_{k=1}^{n/2−1} H_{2k,2k+1} (limits presuppose even n) → H_odd = Σ_{j odd, 1 ≤ j ≤ n−1} H_{j,j+1}, H_even = Σ_{j even, 1 ≤ j ≤ n−1} H_{j,j+1}, for every n ∈ ℕ (n ≤ 1: no bonds, H = 0); reason: for even n the sums are the paper's; odd n (and the trivial n ≤ 1) are added cases, so the statement specializes to the source
--   - reading: ‖S₁(t) − e^{−itH}‖ = O(nt²), ‖S_{2k}(t) − e^{−itH}‖ = O(nt^{2k+1}) → ∃ C (resp. ∀ k ≥ 1 ∃ C_k) chosen before n, H and t, bounding the error by C·n·t² (resp. C_k·n·t^{2k+1}) for all n, all normalized H and all t ≥ 0; reason: the point of the result is the linear scaling in n with constants independent of n and H (p. 2, Eqs. (6)-(7) and (57)-(58)); evolution times are t ≥ 0; for t ≥ 1 the bound is implied by unitarity (error ≤ 2), so this is no stronger than a small-t reading
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Main result, Eq. (3), p. 2

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
import Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Main result, Eq. (3) (arXiv:1901.00564v2, p. 2). For normalized `n`-qubit lattice
Hamiltonians (`max_j ‖H_{j,j+1}‖ ≤ 1`), in the spectral norm,
`‖S₁(t) − e^{−itH}‖ = O(nt²)` and, for every `k ≥ 1`, `‖S_{2k}(t) − e^{−itH}‖ = O(nt^{2k+1})`,
with `S₁`, `S_{2k}` the even-odd formulas (1)-(2). The constants are uniform: one `C` (one `C_k`
for each `k`) for all `n`, all normalized lattice Hamiltonians and all `t ≥ 0`. -/
theorem eq3_main_result :
    (∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized → ∀ t : ℝ, 0 ≤ t →
      ‖S1 L.Hodd L.Heven t - U L.H t‖ ≤ C * (n : ℝ) * t ^ 2) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized →
      ∀ t : ℝ, 0 ≤ t → ‖S2k L.Hodd L.Heven k t - U L.H t‖ ≤ C * (n : ℝ) * t ^ (2 * k + 1)) := by sorry

end LatticeTrotter
