-- Prove2me | Theorems.hex_e3.hex_9d.Thm_SutterCapApprox_claim_F_2
-- name    : SutterCapApprox.claim_F_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:04.699418+00:00
-- url     : https://prove2.me/theorems/e39da5c7-fcf8-577f-81b1-adb2c181f9b1
-- title:
--   Claim F.2: $\|xx^\top-yy^\top\|_{tr}\le2\sqrt n\|x-y\|_1$ on the simplex
-- statement:
--   For $n\ge1$, the function $\Delta_n\ni x\mapsto f(x)=xx^\top\in\mathbb R^{n\times n}_{\ge0}$ satisfies $\|f(x)-f(y)\|_{tr}\le2\sqrt n\|x-y\|_1$ for all $x,y\in\Delta_n$.
--
--   Differences from the source:
--   - encoding: trace norm of the real matrix xx^⊤ − yy^⊤ → trace norm of the same matrix with complex entries; reason: same singular values
--   - encoding: Δ_n → hypothesis 1 ≤ n; reason: Δ₀ is empty
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim F.2 (proof of Lemma 4.6), p. 30

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim F.2 (proof of Lemma 4.6), arXiv:1407.8202v1, p. 30. The function
`Δ_n ∋ x ↦ f(x) = x x^⊤ ∈ ℝ^{n×n}_{≥0}` satisfies `‖f(x) − f(y)‖_tr ≤ 2√n ‖x − y‖₁`. -/
theorem claim_F_2 {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    SuperaddPerm.traceNorm ((Matrix.vecMulVec x x - Matrix.vecMulVec y y).map (fun t : ℝ => (t : ℂ)))
      ≤ 2 * Real.sqrt n * ∑ i, |x i - y i| := by sorry

end SutterCapApprox
