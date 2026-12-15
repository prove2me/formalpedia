-- Prove2me | Theorems.hex_f4.hex_7b.Thm_FermiLeeYang_time_reversal_form
-- name    : FermiLeeYang.time_reversal_form
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:39.042063+00:00
-- url     : https://prove2.me/theorems/f47b2523-ac52-59b9-975e-1ed50ec32684
-- title:
--   Section 1.2 — a Hermitian $t$ is time-reversal invariant ($J^TtJ=t^*$) iff $t=C\otimes I_2+i\sum_\alpha D_\alpha\otimes\sigma_\alpha$, $C$ real symmetric, $D_\alpha$ real antisymmetric
-- statement:
--   Let $S$ be a finite set of sites and $t$ a Hermitian matrix on $\mathbb C^S\otimes\mathbb C^2$, $J=I\otimes i\sigma^y$. Then $J^TtJ=t^*$ (entrywise conjugate) holds if and only if there are real matrices $C,D_x,D_y,D_z$ on $S$ with $C^T=C$, $D_\alpha^T=-D_\alpha$ and $t=C\otimes I_2+i(D_x\otimes\sigma_x+D_y\otimes\sigma_y+D_z\otimes\sigma_z)$.
--
--   Differences from the source:
--   - reading: t, the hopping matrix of the Hamiltonian (9) → t Hermitian; reason: a hopping matrix of a Hamiltonian is Hermitian; without it '⇒' fails (t = i·I ⊗ I₂ is time-reversal invariant and not of the form)
--   - encoding: sites Z_N → an arbitrary finite site type S; reason: relabelling of the sites
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, equivalent form of time-reversal-invariant hopping (after Eq. (9)), p. 4

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.2, time-reversal-invariant hopping.** A Hermitian hopping matrix `t` on `ℂ^S ⊗ ℂ²`
satisfies `Jᵀ t J = t*` (`J = I ⊗ iσ^y`) if and only if `t = C ⊗ I₂ + i Σ_{α ∈ x,y,z} D_α ⊗ σ_α`
with `C` real symmetric and `D_α` real antisymmetric (arXiv:2609.23942v2, Section 1.2, p. 4). -/
theorem time_reversal_form {S : Type*} [Fintype S] [DecidableEq S]
    (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) (ht : t.IsHermitian) :
    (timeRevJ S)ᵀ * t * timeRevJ S = t.map star ↔
      ∃ C Dx Dy Dz : Matrix S S ℝ, Cᵀ = C ∧ Dxᵀ = -Dx ∧ Dyᵀ = -Dy ∧ Dzᵀ = -Dz ∧
        t = kroneckerMap (· * ·) (C.map (↑)) (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          Complex.I • (kroneckerMap (· * ·) (Dx.map (↑)) FermiCap.Gaussian.pauliX +
            kroneckerMap (· * ·) (Dy.map (↑)) FermiCap.Gaussian.pauliY +
            kroneckerMap (· * ·) (Dz.map (↑)) FermiCap.Gaussian.pauliZ) := by sorry

end FermiLeeYang
