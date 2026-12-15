-- Prove2me | Theorems.hex_e0.hex_80.Thm_PhiFourQSim_eq_54
-- name    : PhiFourQSim.eq_54
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:59.46369+00:00
-- url     : https://prove2.me/theorems/e0802186-23ed-5893-8b7a-2fe844da210b
-- title:
--   Eq. (54)-(55) (proof of Proposition 4) — the on-site potential has least value $-3m_0^4/(2\lambda_0)$ and $\langle\sum_x a^dU(x)\rangle\ge -3\mathcal V m_0^4/(2\lambda_0)$
-- statement:
--   Let $m_0^2\le 0<\lambda_0$.
--
--   (54) The least value of $u(y)=\frac{m_0^2}{2}y^2+\frac{\lambda_0}{4!}y^4$ over $y\in\mathbb R$ is $U_{\min}=-\frac{3m_0^4}{2\lambda_0}$, and it is attained.
--
--   (55) For every finite lattice $\Omega$, every lattice spacing $a>0$, every dimension $d$, all symmetric field operators $\phi(x)$ on a complex inner-product space $K$ and every unit vector $\psi\in K$,
--   $$\Big\langle\psi\Big|\sum_{x\in\Omega}a^dU(x)\Big|\psi\Big\rangle\ \ge\ -\frac{3\mathcal V m_0^4}{2\lambda_0},\qquad \mathcal V=|\Omega|a^d\text{ the physical volume.}$$
--
--   Differences from the source:
--   - reading: U_min, 'the minimal eigenvalue' of U(x) → the least value (IsLeast of Set.range) of the real polynomial u(y) = (m0sq/2)y² + (lam0/24)y⁴; reason: φ(x) has continuous spectrum and no eigenvectors; the minimum of the spectrum of U(x) is min_y u(y), which is what the proof computes
--   - reading: 'If m_0² ≤ 0 and λ > 0' (p. 26) → m0sq ≤ 0 ∧ 0 < lam0; reason: λ is a typo for λ_0, the coupling in (53) and in the hypothesis λ_0 > 0 of Proposition 4
--   - generalization: Ω = aℤ^d_L̂, the L̂×…×L̂ periodic lattice (p. 5) → any finite type Ω of sites; reason: the statement and proof use Ω only as a finite index set; the periodic lattice Fin d → ZMod L̂ is a Fintype, so the Lean statement specializes to it
--   - generalization: φ(x) Hermitian field operators (p. 5) → φ x any symmetric ℂ-linear maps K → K on a complex inner-product space K; reason: the proof never uses (2); the paper's model (multiplication by φ_x and −i a^{-d} ∂/∂φ_x on Schwartz functions in L²(ℝ^Ω), which satisfy (2) there) is an instance
--   - reading: any state |ψ⟩ and ⟨ψ|Σ_x a^d U(x)|ψ⟩ → a unit vector ψ in the common invariant domain K of the field operators; ⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫ (PhiFourQSim.expect); reason: the paper does not specify operator domains; ⟨ψ|H|ψ⟩ and the moments are defined for ψ in such a domain, states are normalized (p. 22), and ⟪ψ, Aψ⟫ is real for symmetric A, so the real part loses nothing
--   - encoding: m_0² (a real bare parameter that may be ≤ 0), m_0⁴, 4! → m0sq : ℝ, m0sq ^ 2, 24; reason: Lean convention; m_0² is a parameter, not the square of a real number; same instances
--   - encoding: V, 'the physical volume' → physVol Ω a d = card Ω · a^d; reason: the physical volume is the number of sites times a^d (p. 11: V = 𝒱/a^d); same instances
-- source:
--   arXiv:1111.3633v2, Eq. (54) (proof of Proposition 4), p. 26

import Mathlib
import Definitions.hex_a9.hex_c7.Def_PhiFourQSim_physVol
import Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
import Definitions.hex_d6.hex_cc.Def_PhiFourQSim_OnSitePotential

set_option autoImplicit false

namespace PhiFourQSim

/-- **Eq. (54)-(55) (proof of Proposition 4)** (arXiv:1111.3633v2, p. 26). Let `m₀² ≤ 0 < λ₀`.
(54) The least value of the on-site potential `u(y) = (m₀²/2) y² + (λ₀/4!) y⁴` over real field
values `y` is `U_min = −3m₀⁴/(2λ₀)` (attained).
(55) For every finite lattice `Ω`, spacing `a > 0`, dimension `d`, symmetric field operators
`φ(x)` on a domain `K` and every normalized `ψ ∈ K`,
`⟨ψ| Σ_x a^d U(x) |ψ⟩ ≥ −3 𝒱 m₀⁴/(2λ₀)`, with `𝒱 = card Ω · a^d` the physical volume.

**Formalization Note** `U_min`, called the "minimal eigenvalue" of `U(x)` on p. 26, is formalized
as the least value of the real polynomial `u` (the spectrum of `φ(x)` is continuous, so `U(x)` has no
eigenvectors); `m₀⁴ = m0sq ^ 2`. -/
theorem eq_54 {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (m0sq lam0 : ℝ) (hm : m0sq ≤ 0) (hlam : 0 < lam0) :
    IsLeast (Set.range (onSitePoly m0sq lam0)) (-(3 * m0sq ^ 2 / (2 * lam0))) ∧
    ∀ (a : ℝ) (d : ℕ), 0 < a → ∀ (φ : Ω → K →ₗ[ℂ] K), (∀ x, (φ x).IsSymmetric) →
      ∀ ψ : K, ‖ψ‖ = 1 →
        -3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0) ≤
          expect (∑ x, ((a ^ d : ℝ) : ℂ) • onSitePotential m0sq lam0 (φ x)) ψ := by sorry

end PhiFourQSim
