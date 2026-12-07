-- Prove2me | Theorems.hex_dc.hex_7f.Thm_AdessoEoF_eq_S72
-- name    : AdessoEoF.eq_S72
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:08.472991+00:00
-- url     : https://prove2.me/theorems/dc7f99a2-befd-5be2-8841-42c96717bdbf
-- title:
--   Eq. (S72) — $\rho_{V_q+N}$ is a Gaussian mixture of displaced TMSVs with $\langle\hat D_t\rangle=d_t(q)$
-- statement:
--   Let $0\le q<1$, $t=\tan\theta$ with $0<\theta\le\pi/4$, $u,v\ge0$, $k_x=(\cos\theta,0,\sin\theta,0)$, $k_p=(0,\cos\theta,0,-\sin\theta)$, and let $W(\xi)$ be the local displacement by $\xi=Xk_x+Yk_p$, where $X,Y$ are independent centered Gaussian variables of variances $u/2$, $v/2$ (zero variances allowed).
--
--   1. The centered Gaussian state with covariance $V'=V_q+N_{t,u,v}$ is
--   $$
--   \rho_{V'}=\mathbb E_{X,Y}\big[W(\xi)|\Psi_q\rangle\langle\Psi_q|W(\xi)^\dagger\big].
--   $$
--   2. Every component $W(\xi)|\Psi_q\rangle$ has $\langle\hat D_t\rangle=d_t(q)$ and entanglement $\mathcal E(q)$.
--
--   This is the optimal Gaussian decomposition: the entanglement is carried by identical squeezed vacua.
--
--   Differences from the source:
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - encoding: $E(\psi)=S(\rho_A)=-\sum_k c_k^2\ln c_k^2$ → von Neumann entropy (nats) of $\mathrm{Tr}_B|\psi\rangle\langle\psi|$ from a spectral decomposition, valued in $[0,\infty]$; reason: the eigenvalues of $\rho_A$ are the squared Schmidt coefficients; same value
--   - encoding: the operator identity (S72) → equality of all Fock matrix entries, the average a Bochner integral over the product of two Gaussian laws (a point mass for zero variance); reason: a bounded operator is determined by its matrix entries
--   - encoding: the local displacement $W(\xi)$ → $W(\xi)=D(\alpha_A)\otimes D(\alpha_B)$, $\alpha=(\xi_x+i\xi_p)/\sqrt2$, with $W(\xi)^\dagger RW(\xi)=R+\xi$; reason: the convention under which $W(\xi)^\dagger X_tW(\xi)=X_t+\ell_x^{\mathsf T}\xi$ as on p. 11
--   - generalization: the canonical-form parameters, with $q\le t$ → every $0\le q<1$; reason: the construction on p. 11 does not use $q\le t$; it specializes to the canonical form
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 11, Eqs. (S71)-(S72)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace AdessoEoF

/-- **Optimal Gaussian ensemble, Eq. (S72).** arXiv:2608.01909v3, p. 11. Let `0 ≤ q < 1`,
`t = tan θ` with `0 < θ ≤ π/4` (i.e. `0 < t ≤ 1`, `θ = arctan t`), `u, v ≥ 0`,
`k_x = (cos θ, 0, sin θ, 0)`, `k_p = (0, cos θ, 0, −sin θ)` and `ξ = X k_x + Y k_p` with `X`, `Y`
independent centered Gaussian variables of variances `u/2`, `v/2` (a point mass when the variance
is zero).
1. The centered Gaussian state with covariance matrix `V_q + N_{t,u,v}` is the average
   `ρ_{V′} = E_{X,Y}[W(ξ)|Ψ_q⟩⟨Ψ_q|W(ξ)†]` (entrywise in the Fock basis).
2. Every component `W(ξ)|Ψ_q⟩` (every real `X`, `Y`) has `⟨D̂_t⟩ = d_t(q)` and entanglement
   `E = ℰ(q)`. -/
theorem eq_S72 (q t u v : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let c := Real.cos (Real.arctan t)
    let s := Real.sin (Real.arctan t)
    let ξ : ℝ × ℝ → Fin 2 ⊕ Fin 2 → ℝ := fun XY =>
      Sum.elim ![XY.1 * c, XY.2 * c] ![XY.1 * s, -(XY.2 * s)]
    (∀ ρ : TwoModeIdx → TwoModeIdx → ℂ, IsGaussian2 ρ 0 (Vq q + Nnoise t u v) →
      ∀ x y : TwoModeIdx,
        ρ x y = ∫ XY, dispVec (ξ XY) (tmsv q) x * conj (dispVec (ξ XY) (tmsv q) y)
          ∂((gaussianReal 0 (u / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal))) ∧
    (∀ XY : ℝ × ℝ,
      eprExp false t () () (dispVec (ξ XY) (tmsv q)) = ENNReal.ofReal (dt t q) ∧
        entEntropy (dispVec (ξ XY) (tmsv q)) = ENNReal.ofReal (calE q)) := by sorry

end AdessoEoF
