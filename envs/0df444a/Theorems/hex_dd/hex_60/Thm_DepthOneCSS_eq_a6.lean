-- Prove2me | Theorems.hex_dd.hex_60.Thm_DepthOneCSS_eq_a6
-- name    : DepthOneCSS.eq_a6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:20.533562+00:00
-- url     : https://prove2.me/theorems/dd6027b6-4eb2-5233-b067-c1ca545764ea
-- title:
--   Eq. (A6) — $d_{\mathrm{part}}(Q;B)=\min\{d(S),d_{\mathrm{part}}(K;B_K)\}$ for disjoint sets without a twist
-- statement:
--   Let $S$, $K$ be positive CSS codes and the sets $F_i$ disjoint, with $N=0$ or every CNOT of $V_N$ inside one set $F_i$. Let $B$ be the partition of the qubits of $Q$ into the sets $F_i$ and singletons for the other kernel qubits, and $B_K$ the partition of the kernel qubits grouping the kernel qubits of each $F_i$, other kernel qubits singletons. Then $d_{\mathrm{part}}(Q;B)=\min\{d(S),d_{\mathrm{part}}(K;B_K)\}$, and a kernel without logical qubits has $d_{\mathrm{part}}(K;B_K)=\infty$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - encoding: 'every CNOT of V_N stays inside one set F_i' → N_qi = 1 implies M_iq = 1; reason: the CNOT from seed qubit i onto kernel qubit q lies in F_i exactly when q ∈ F_i
-- source:
--   arXiv:2610.06730v1, Eq. (A6) (Appendix A 4, PDF 17), p. 17

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (A6) (Appendix A 4, p. 17). At `N = 0` and for disjoint sets `F_i`,
`d_part(Q; B) = min{d(S), d_part(K; B_K)}`, where `B` is the partition into the sets `F_i` and
singletons for the other kernel qubits and `B_K` groups the kernel qubits of each `F_i` and keeps
every kernel qubit outside the sets as a singleton; a kernel without logical qubits contributes
`∞`. The same holds at `N ≠ 0` when every CNOT of `V_N` stays inside one set `F_i`. -/
theorem eq_a6 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (hdisj : SetsDisjoint M)
    (hN : N = 0 ∨ ∀ q i, N q i = 1 → M i q = 1) :
    (coupledCode S K M N).partDist (partitionF M) =
      min S.dist (K.partDist fun q => partitionF M (Sum.inr q)) ∧
    (K.IsStabilizerState → K.partDist (fun q => partitionF M (Sum.inr q)) = ⊤) := by sorry

end DepthOneCSS
