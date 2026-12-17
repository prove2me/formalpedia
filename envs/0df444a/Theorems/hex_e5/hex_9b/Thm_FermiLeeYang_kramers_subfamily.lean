-- Prove2me | Theorems.hex_e5.hex_9b.Thm_FermiLeeYang_kramers_subfamily
-- name    : FermiLeeYang.kramers_subfamily
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:18.313587+00:00
-- url     : https://prove2.me/theorems/e59b25f0-2252-536a-9abc-20840bf64770
-- title:
--   Section 1.4, Eqs. (22)–(24) — for $A=0$, $B=JB^*J^T$: $H_0=\lambda+\sum h_{ij}b_i^\dagger b_j$, $h=BJ$ Hermitian, $\Theta=JK$ with $\Theta^2=-I$, $\Theta h\Theta^{-1}=h$
-- statement:
--   Let $N=2N'$ modes be grouped in pairs $(j,0),(j,1)$ (Jordan–Wigner modes $2j,2j+1$; the paper's modes $2j-1,2j$ with 1-based $j$), $J=I\otimes i\sigma^y$, and $B$ antisymmetric with $B=JB^*J^T$ (Eq. (22)), $A=0$. With $b_{(j,0)}=(a_{(j,0)}-a^\dagger_{(j,1)})/\sqrt2$, $b_{(j,1)}=(a^\dagger_{(j,0)}+a_{(j,1)})/\sqrt2$ (Eq. (23)) and $h=BJ$: $H_0=\lambda I+\sum_{x,y}h_{xy}b_x^\dagger b_y$ with $\lambda=-\tfrac12\mathrm{Tr}\,h$ (Eq. (24)); $h$ is Hermitian; $JJ^*=-I$ (that is $\Theta^2=-I$ for $\Theta=JK$); and $Jh^*J^{-1}=h$ (that is $\Theta h\Theta^{-1}=h$).
--
--   Differences from the source:
--   - encoding: N even, pairs of modes (2j−1, 2j), j ∈ [N/2] (1-based) → N = N′·2, pair j (0-based) = labels (j, 0), (j, 1) = Jordan–Wigner modes 2j, 2j+1 (finProdFinEquiv); reason: relabelling of the same pairs
--   - encoding: Θ = JK (K complex conjugation): Θ² = −I and ΘhΘ⁻¹ = h → J J* = −1 and J h* J⁻¹ = h; reason: Θ² = J K J K = J J*, ΘhΘ⁻¹ = J K h K J⁻¹ = J h* J⁻¹
--   - reading: 'yields a Kramers-invariant H₀ … precisely the SPF condition of [WZ05]' → the identity (24), Hermiticity of h and the two Kramers relations; reason: the sign-problem criterion of [WZ05] is quoted, not a result of the paper
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.4, Kramers-invariant pairing subfamily (Eqs. (22)–(24)), p. 8

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.4, Kramers-invariant pairing subfamily** (Eqs. (22)–(24)). Let `N = 2N′` modes be
grouped in pairs `(j, 0), (j, 1)` (Jordan–Wigner modes `2j, 2j+1`), and let `A = 0` and `B` be
antisymmetric with `B = J B* Jᵀ`, `J = I ⊗ iσ^y`. With the modes `b` of Eq. (23) and `h = BJ`:
`H₀ = λ I + Σ_{i,j} h_ij b_i† b_j` with `λ = −½ Tr h`; `h` is Hermitian; and `Θ = JK` satisfies
`Θ² = J J* = −I` and `ΘhΘ⁻¹ = J h* J⁻¹ = h` (arXiv:2609.23942v2, Section 1.4, Eqs. (22)–(24), p. 8). -/
theorem kramers_subfamily (N' : ℕ) (B : Matrix (Fin N' × Fin 2) (Fin N' × Fin 2) ℂ)
    (hB : Bᵀ = -B) (hBJ : B = timeRevJ (Fin N') * B.map star * (timeRevJ (Fin N'))ᵀ) :
    H0 (0 : Matrix (Fin (N' * 2)) (Fin (N' * 2)) ℂ) (B.reindex finProdFinEquiv finProdFinEquiv) =
        (-(1 / 2 : ℂ) * (B * timeRevJ (Fin N')).trace) • (1 : Op (N' * 2)) +
          ∑ x, ∑ y, (B * timeRevJ (Fin N')) x y •
            ((kramersModes N' x)ᴴ * kramersModes N' y) ∧
      (B * timeRevJ (Fin N')).IsHermitian ∧
      timeRevJ (Fin N') * (timeRevJ (Fin N')).map star = -1 ∧
      timeRevJ (Fin N') * (B * timeRevJ (Fin N')).map star * (timeRevJ (Fin N'))⁻¹ =
        B * timeRevJ (Fin N') := by sorry

end FermiLeeYang
