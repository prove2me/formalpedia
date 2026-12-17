-- Prove2me | Theorems.hex_ea.hex_04.Thm_DepthOneCSS_kernel_z
-- name    : DepthOneCSS.kernel_z
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:17.782635+00:00
-- url     : https://prove2.me/theorems/ea040f45-67d8-5f7c-9849-9c6218651670
-- title:
--   Kernel Z stabilizers — enlarging $K_Z$ lowers $d_Z$ and raises $d_X$; the all-plus kernel maximizes $d_Z$
-- statement:
--   For a positive CSS seed $S$, fixed $M$ and $N$, and kernels $K$, $K'$ without logical qubits with $K_Z\subseteq K'_Z$: $d_Z(Q_{K'})\le d_Z(Q_K)$ and $d_X(Q_K)\le d_X(Q_{K'})$. In particular the all-plus kernel ($K_Z=0$) gives the largest $d_Z$ for given $M$ and $N$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - reading: 'enlarging K_Z' for kernels without logical qubits → two stabilizer-state kernels with K_Z ⊆ K'_Z (so K'_X = K'_Z^⊥ ⊆ K_X); reason: Appendix A 2 compares the minimizations over y ∈ K_Z and v ∈ K_Z^⊥
-- source:
--   arXiv:2610.06730v1, Kernel Z stabilizers (Section IV B, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Kernel Z stabilizers (Sec. IV B, p. 7; Appendix A 2, p. 15). For fixed `M` and `N` and
kernels without logical qubits, enlarging `K_Z` can only lower `d_Z` and can only raise `d_X`;
hence the all-plus kernel (`K_Z = 0`) gives the largest `d_Z`. -/
theorem kernel_z {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (hS : S.IsValid) (K K' : CSSCode κ)
    (hK0 : K.IsStabilizerState) (hK'0 : K'.IsStabilizerState) (hsub : K.SZ ≤ K'.SZ)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K' M N).dZ ≤ (coupledCode S K M N).dZ ∧
    (coupledCode S K M N).dX ≤ (coupledCode S K' M N).dX ∧
    (coupledCode S K' M N).dZ ≤ (coupledCode S (allPlus κ) M N).dZ := by sorry

end DepthOneCSS
