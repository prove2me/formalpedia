-- Prove2me | Theorems.hex_ef.hex_f5.Thm_FasterRandDD_eq_12
-- name    : FasterRandDD.eq_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:59.676157+00:00
-- url     : https://prove2.me/theorems/eff50fbf-6dd6-5f2d-a2ad-542962fbca5b
-- title:
--   Eq. (12) — randomized CDD_K: ‖R − U₀‖_⋄ ≤ ‖D − U₀‖² + J²T[2 + T(2β+J)]τ
-- statement:
--   Let the system be $n$ qubits and the bath finite-dimensional, $H_{SB}=\sum_j(X_j\otimes B_{X,j}+Y_j\otimes B_{Y,j}+Z_j\otimes B_{Z,j})$ with Hermitian $B$'s, $J=\sum_j(\|B_{X,j}\|+\|B_{Y,j}\|+\|B_{Z,j}\|)$, $H_0$ Hermitian and commuting with $X^{\otimes n},Y^{\otimes n},Z^{\otimes n}$, $\beta=\|H_0\|$, $K\ge1$, $\tau\ge0$, $T=4^K\tau$, $D$ the CDD$_K$ propagator and $U_0=e^{-iH_0T}$. The sequence-randomized protocol (8) with $G=\{I,X,Y,Z\}^{\otimes n}$, $\mathcal R(\rho)=\frac14\sum_{g\in G}(gDg^\dagger)\rho(gDg^\dagger)^\dagger$, satisfies
--   $$\|\mathcal R-\mathcal U_0\|_\diamond\le\|D-U_0\|^2+J^2T\,[2+T(2\beta+J)]\,\tau ,\qquad \mathcal U_0(\rho)=U_0\rho U_0^\dagger .$$
--
--   Differences from the source:
--   - reading: 'the first-order sequence-randomized DD protocol' after Eq. (11) → R built from the CDD_K propagator D of Eq. (11), every K ≥ 1; reason: (12) is stated in the setting of the Example (Eq. (11)) and applies Theorem 1 to its D
--   - encoding: G = {I^{⊗n}, X^{⊗n}, Y^{⊗n}, Z^{⊗n}} (a group up to phase) → the uniform average over the four-element family σ_α^{⊗n}, α = 0..3; reason: R depends on g only through g(·)g†, where phases cancel; same channel for every n
--   - reading: Theorem statement silent on [pulses, H₀] → H₀ commutes with X^{⊗n}⊗I, Y^{⊗n}⊗I, Z^{⊗n}⊗I; reason: standing assumption Eq. (7) (p. 3): every pulse commutes with H₀; without it D ≠ U₀ already at H_SB = 0
--   - encoding: H_SB Hermitian (a Hamiltonian) → each B_{α,j} Hermitian; reason: the Pauli decomposition is unique, so H_SB is Hermitian exactly when every B_{α,j} is
--   - encoding: D = ∏_{ℓ=0}^{L−1} g_ℓ e^{−i(H₀+H_SB)τ} g_ℓ† (order of the product not specified) → D = F_{L−1}⋯F₀ (interval ℓ = 0 acts first); reason: this is the order of the toggling frame V(t) = g_ℓ H_SB g_ℓ† on [ℓτ,(ℓ+1)τ) used in (S124)-(S125), (S57), (S68)
--   - reading: an arbitrary bath (dimension not stated) and channels in the diamond/trace norm framework of Watrous [46] → finite-dimensional system and bath of arbitrary dimensions (finite index types); reason: the paper's channel framework (diamond and trace norms, partial trace) is finite-dimensional; planning decision recorded in BRIEF standing assumptions
--   - encoding: ‖·‖_⋄ (unhalved, (S162)) → the published unhalved diamond norm RandomDimReduction.Channel.diamond (reference of the input's dimension), valued in ℝ≥0∞, compared with ENNReal.ofReal of the real bound; reason: same norm; the bound is nonnegative so the ℝ≥0∞ comparison is the real one
--   - generalization: H₀ = H_S⊗I_B + I_S⊗H_B (p. 2, Eq. (6)) → any Hermitian H₀ on H_S⊗H_B commuting with X^{⊗n}⊗I, Y^{⊗n}⊗I, Z^{⊗n}⊗I; reason: the statement and its proof use only Hermiticity, β = ‖H₀‖ and the commutation of the pulses with H₀; every H_S⊗I_B + I_S⊗H_B is such an H₀, so the item specializes to the printed claim
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Eq. (12), p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-!
Eq. (12) (randomized CDD_K bound) — Yi, Kim, Marvian, *Faster Randomized Dynamical
Decoupling*, arXiv:2409.18369v2, main text p. 3, Eq. (12) (PDF p. 3).

Setting of Theorem S4 (Eq. (11)): `n` qubits, finite bath `b`, 1-local `H_SB` with Hermitian
`B`'s, `J = Σ_j (‖B_{X,j}‖ + ‖B_{Y,j}‖ + ‖B_{Z,j}‖)`, Hermitian `H₀` commuting with the global
Paulis, `β = ‖H₀‖`, `K ≥ 1`, `τ ≥ 0`, `T = 4^K τ`, `D` the CDD_K propagator. `R` is the
sequence-randomized channel (8) averaging over the four elements `G = {I, X, Y, Z}^{⊗n}`;
`U₀(ρ) = U₀ ρ U₀†`, `U₀ = e^{-iH₀T}`. `‖·‖_⋄` is the published unhalved diamond norm
(reference of the input's dimension), valued in `ℝ≥0∞`.
-/

namespace FasterRandDD

theorem eq_12 {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j α, (B j α).IsHermitian)
    (H0 : Matrix (Qubits n × b) (Qubits n × b) ℂ) (hH0 : H0.IsHermitian)
    (hcomm : ∀ α : Fin 4, Commute H0 (liftSys b (globalPauli n α)))
    (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let J := couplingStrength B
    let β := ‖H0‖
    let T : ℝ := 4 ^ K * τ
    let D := ddPropagator H0 (localCoupling B) (cddFrame n K) (fun _ => τ)
    let U0 := freeEvol H0 T
    RandomDimReduction.Channel.diamond
        (fun ρ => randChannel (fun α : Fin 4 => globalPauli n α) D ρ - conjChannel U0 ρ) ≤
      ENNReal.ofReal (‖D - U0‖ ^ 2 + J ^ 2 * T * (2 + T * (2 * β + J)) * τ) := by sorry
