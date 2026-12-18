-- Prove2me | Theorems.hex_f0.hex_3b.Thm_SuperaddPerm_sec44_rectangle_identity
-- name    : SuperaddPerm.sec44_rectangle_identity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:51.413042+00:00
-- url     : https://prove2.me/theorems/f03b5a66-2903-5130-8e2e-da276937b60e
-- title:
--   Section 4.4 — the $\mathbb F_{197^2}$-Weyl family (185) satisfies the rectangle trace identity and preserves the exact Bell output (133)
-- statement:
--   For $k=195$, $m=39$, $\ell=197$ and $R_{\alpha,\beta}=W(A_\alpha B_\beta)$ of (185): for a nondegenerate rectangle the product of the four matrices is, up to a scalar phase, the Weyl matrix indexed by $(A_{\alpha_1}-A_{\alpha_0})(B_{\beta_0}-B_{\beta_1})\ne0$, so its normalized trace vanishes; thus the family (unitary) satisfies the rectangle trace identity (115) and preserves the exact Bell output (133): with $q=5$ ($t=5/39$), for every $N\ge2$, every tuple $\sigma_N$ and every isometry $J_N$ with $J_NJ_N^*=P^\sigma_N$ ($r_N=1\,460\,730\,375(N-1)$),
--
--   $$(\Phi^\sigma_N\otimes\bar\Phi^\sigma_N)(\psi^+_{r_N})=\tfrac5{39}\psi^+_{195}+\tfrac{34}{39}I_{195^2}/195^2.$$
--
--   Differences from the source:
--   - reading: 'this family satisfies the rectangle trace identity and preserves the exact Bell output (133)' → IsPhaseFamily R185 (unitary and (115)) and the identity (133) for k = 195, m = 39, q = 5, ℓ = 197, every N ≥ 2, every tuple and every isometry J with J J* = P; reason: (133) is the Bell identity of Theorem 3.4 for the family at hand, with t = 5/39 from (184)
--   - encoding: F_197(√2), W(x + y√2) = X^x Z^y, ℤ_195, ℤ_39 inside F_197 → R185 ξ = weyl 197 (ac + 2bd mod 197) (ad + bc mod 197) with a, b, c, d the values of the residues; reason: (a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2 in F_197(√2); same matrices
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 4.4, family (185) satisfies the rectangle trace identity, p. 27

import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Section 4.4, family (185) satisfies the rectangle trace identity, arXiv:2608.25961v2, p. 27.
For `k = 195`, `m = 39`, `ℓ = 197` and the `F_{197²}`-Weyl family `R_{α,β} = W(A_α B_β)` of (185):
the `R_ξ` are unitaries satisfying the rectangle trace identity (115) (for a nondegenerate rectangle
the product of the four matrices is, up to a phase, the Weyl matrix indexed by
`(A_{α₁} − A_{α₀})(B_{β₀} − B_{β₁}) ≠ 0`, whose normalized trace vanishes); and the family
preserves the exact Bell output (133): for `q = 5` (`t = 5/39`), every `N ≥ 2`, every tuple `σ_N`
and every isometry `J_N` with `J_N J_N* = P^σ_N`,
`(Φ^σ_N ⊗ Φ̄^σ_N)(ψ⁺_{r_N}) = (5/39) ψ⁺_195 + (34/39) I/195²`, `r_N = 1 460 730 375 (N − 1)`. -/
theorem sec44_rectangle_identity :
    IsPhaseFamily R185 ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ σ : Theta 195 39 → Equiv.Perm (Fin N),
      ∀ J : Matrix (HI 195 39 N 197) (Fin (1460730375 * (N - 1))) ℂ,
        Jᴴ * J = 1 → J * Jᴴ = Pmat 5 R185 σ →
          stinespring (isoTensor J (conjMat J)) (maxEnt (Fin (1460730375 * (N - 1)))) =
            rhoKT 195 (5 / 39) := by sorry

end SuperaddPerm
