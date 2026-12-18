-- Prove2me | Theorems.hex_fc.hex_d4.Thm_SFHeisGap_eq_12
-- name    : SFHeisGap.eq_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:44.188877+00:00
-- url     : https://prove2.me/theorems/fcd45a1c-cdfa-5703-a69e-78dc5c3d871e
-- title:
--   Eq. (12) — spectral ratio $\alpha=\lambda_\phi/\lambda_*\le r^{-2}$
-- statement:
--   Let $r>1$, $K\in LY(r)$ a positive semidefinite $n$-qubit operator, $\psi\in LY(r)$ an eigenvector of $K$ with eigenvalue $\lambda_*>0$, and $\phi$ any eigenvector of $K$ with eigenvalue $\lambda_\phi>0$ linearly independent of $\psi$. Then $\alpha=\lambda_\phi/\lambda_*\le1/r^2$ (12).
--
--   Differences from the source:
--   - generalization: ψ = Π*|0^n⟩, the power-method eigenvector of Eqs. (9)-(11), with eigenvalue λ* → ψ any eigenvector of K in LY(r) with eigenvalue λ* > 0; reason: Π*|0^n⟩ is such an eigenvector by Eqs. (9)-(11), so the statement specializes to the paper's; the paper's argument uses only these properties of ψ
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Eq. (12) (proof of Theorem 2), p. 6

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Eq. (12)** (arXiv:2607.14401v1, proof of Theorem 2, p. 6). Let `r > 1`, `K` a positive
semidefinite `n`-qubit operator in `LY(r)`, `ψ ∈ LY(r)` an eigenvector of `K` with eigenvalue
`λ* > 0` (e.g. `ψ = Π*|0^n⟩` of Eqs. (9)-(11)), and `ϕ` any eigenvector of `K` with eigenvalue
`λ_ϕ > 0` linearly independent of `ψ`. Then the spectral ratio satisfies
`α = λ_ϕ/λ* ≤ 1/r²`. -/
theorem eq_12 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ]) :
    lphi / lstar ≤ 1 / r ^ 2 := by sorry

end SFHeisGap
