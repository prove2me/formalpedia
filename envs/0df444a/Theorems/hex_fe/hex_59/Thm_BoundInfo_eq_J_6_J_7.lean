-- Prove2me | Theorems.hex_fe.hex_59.Thm_BoundInfo_eq_J_6_J_7
-- name    : BoundInfo.eq_J_6_J_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:24.266429+00:00
-- url     : https://prove2.me/theorems/fe59df86-e127-57b7-b2e7-b7dfbc8bd907
-- title:
--   Eqs. (J.6)-(J.7): the rank-one refinement of Eve's POVM carries no extra information
-- statement:
--   For every $2\le\alpha\le4$, every outcome $z$ and every enumeration $n_z:S_z\to\{0,\dots,r_z-1\}$ (a bijection) of $S_z=\{k:q_\alpha(z\mid k)>0\}$, the vectors $|\eta_{z,\ell}\rangle$ of (J.5) satisfy $\sum_{\ell=0}^{r_z-1}|\eta_{z,\ell}\rangle\langle\eta_{z,\ell}|=E_z$ (J.6), and $P(x,y,z,\ell)=\langle\Psi_\alpha|A_x\otimes B_y\otimes|\eta_{z,\ell}\rangle\langle\eta_{z,\ell}||\Psi_\alpha\rangle=P(x,y,z)/r_z$ for all $x,y,\ell$ (J.7), so given $z$ the index $\ell$ is uniform and independent of $(X,Y)$.
--
--   Differences from the source:
--   - reading: 'assign consecutive integers n_z(k) = 0, …, r_z − 1 to the elements of S_z' → every bijection n_z : S_z ≃ Fin r (so r = r_z); reason: the assignment is arbitrary; the brief's reading
--   - encoding: P(x, y, z) = Tr[(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩⟨Ψ_α|] → the real part of ⟨Ψ_α|(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩ (Kronecker products, flag index Fin 7 ordered Φ, 01, 12, 20, 10, 21, 02); reason: the trace of a rank-one projector product is this inner product, which is real here
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eqs. (J.6)-(J.7) (rank-one refinement of Eve's POVM), p. 21

import Mathlib
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical Matrix Kronecker

namespace BoundInfo

/-- Eqs. (J.6)-(J.7), arXiv:2607.25838v2, pp. 21-22: for `2 ≤ α ≤ 4`, every outcome `z` and every
enumeration `n_z : S_z ≃ {0, …, r_z − 1}` of `S_z = {k : q_α(z | k) > 0}`, the vectors
`|η_{z,ℓ}⟩` of (J.5) satisfy `∑_{ℓ < r_z} |η_{z,ℓ}⟩⟨η_{z,ℓ}| = E_z`, and
`P(x, y, z, ℓ) = Tr[(A_x ⊗ B_y ⊗ |η_{z,ℓ}⟩⟨η_{z,ℓ}|)|Ψ_α⟩⟨Ψ_α|] = P(x, y, z)/r_z`, so given `z` the
index `ℓ` is uniform and independent of `(X, Y)`. -/
theorem eq_J_6_J_7 (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) (z : Option (Fin 2)) {r : ℕ}
    (nz : {k : Fin 7 // 0 < adaptedProb α z k} ≃ Fin r) :
    (∑ ℓ : Fin r, vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ)) =
      eveEffect α z) ∧
    ∀ (x y : Fin 2) (ℓ : Fin r),
      (star (purification α) ⬝ᵥ (((aliceEffect x ⊗ₖ bobEffect y) ⊗ₖ
          vecMulVec (refinementVec α z nz ℓ) (star (refinementVec α z nz ℓ))) *ᵥ
          purification α)).re =
        adaptedLaw α (x, y, z) / r := by sorry

end BoundInfo
