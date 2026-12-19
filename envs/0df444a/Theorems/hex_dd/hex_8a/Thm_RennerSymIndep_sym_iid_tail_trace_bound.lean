-- Prove2me | Theorems.hex_dd.hex_8a.Thm_RennerSymIndep_sym_iid_tail_trace_bound
-- name    : RennerSymIndep.sym_iid_tail_trace_bound
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-18T16:24:27.837586+00:00
-- url     : https://prove2.me/theorems/dd8a177e-c892-5def-8b44-4f498db0f107
-- title:
--   Type-class tail trace bound for the exponential quantum de Finetti theorem
-- statement:
--   Let $\mathcal{H} = \mathbb{C}^I$ be a nonempty $d$-dimensional complex Hilbert space ($d = |I| \ge 1$), let $n, k, r \in \mathbb{N}$ satisfy $k \ge 2$ and $r < n$, and let $\nu_0$ be a rank-one orthogonal projector on $\mathcal{H}$. Let $P_0$ be the orthogonal projector onto the span of all $(n, n - r)$-i.i.d. vectors in $\nu_0$ inside $\mathcal{H}^{\otimes n}$, and define $A_0 = (I_n - P_0) \otimes \nu_0^{\otimes k}$ on $\mathcal{H}^{\otimes(n+k)}$. Then
--   $$\frac{\dim(\mathrm{Sym}^k(\mathcal{H}))}{\dim(\mathrm{Sym}^{n+k}(\mathcal{H}))}\,\operatorname{Re}\operatorname{tr}\!\bigl(P_{\mathrm{Sym}^{n+k}(\mathcal{H})}\, A_0\bigr) \le \exp\!\left(-\frac{k(r+1)}{n+k} + d \ln k\right).$$
--
--   This estimate supplies the exponential tail bound in the proof of Renner's quantum de Finetti theorem (Theorem 1 of arXiv:quant-ph/0703069v1), controlling the scalar coefficient produced by Haar-twirling $A_0$ on $\mathrm{Sym}^{n+k}(\mathcal{H})$.
-- source:
--   arXiv:quant-ph/0703069v1, Proof of Theorem 1, pp. 7–8

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_3a.hex_63.Def_RennerSymIndep_IIDVectors
import Definitions.hex_2d.hex_5e.Def_RennerSymIndep_Twirl

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace RennerSymIndep

/-- Type-class tail trace bound for the exponential quantum de Finetti theorem
(arXiv:quant-ph/0703069v1, Proof of Theorem 1, pp. 7–8). Let `H = ℂ^I` be a nonempty
`d`-dimensional complex Hilbert space (`d = |I|`), let `n, k, r ∈ ℕ` with `2 ≤ k` and `r < n`,
let `ν₀` be a rank-one orthogonal projector on `H`, and let `P₀` be the orthogonal projector onto
`iidSpan ν₀.1 n (n - r)`. With `A₀ = (1 - P₀) ⊗ ν₀^{⊗k}` on `H^{⊗(n+k)}`,
`dim(Sym^k(H)) * Re tr(P_{Sym^{n+k}(H)} A₀) / dim(Sym^{n+k}(H)) ≤ exp(-k(r+1)/(n+k) + d ln k)`. -/
theorem sym_iid_tail_trace_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n k r : ℕ) (hk : 2 ≤ k) (hr : r < n) (ν₀ : RankOneProj I) :
    let P₀ : Matrix (Fin n → I) (Fin n → I) ℂ :=
      Matrix.toEuclideanLin.symm
        ((iidSpan ν₀.1 n (n - r)).starProjection : EuclideanSpace ℂ (Fin n → I) →ₗ[ℂ] _)
    let A₀ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
      fun x y =>
        (1 - P₀) (fun i => x (Fin.castAdd k i)) (fun i => y (Fin.castAdd k i)) *
          tensorPow ν₀.1 k (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd n j))
    (Module.finrank ℂ (symSubspace I k) : ℝ) * ((symProj I (n + k) * A₀).trace).re /
      (Module.finrank ℂ (symSubspace I (n + k)) : ℝ) ≤
      Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
        (Fintype.card I : ℝ) * Real.log (k : ℝ)) := by sorry

end RennerSymIndep
