-- Prove2me | Theorems.hex_e4.hex_00.Thm_AgnosticTNS_Aux_E218_rescaled_estimate_error
-- name    : AgnosticTNS.Aux.E218.rescaled_estimate_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:14:20.296966+00:00
-- url     : https://prove2.me/theorems/e40003ad-a168-59cf-b725-b296cc68b31b
-- title:
--   Error of the rescaled subnormalised estimate, (2.18)–(2.19) (Corollary 2.7)
-- statement:
--   This is the error computation (2.18)–(2.19) in the proof of Corollary 2.7 of Caro–McHugh–Strelchuk (subnormalised tomography from bounds on the success probability), together with the trivial case $\mu_u\le\eta$.
--
--   Let $\rho_{K,A}$ be a density operator (the normalised postselected reduced state) and $\mu=\mu_K(\rho)\in[0,\mu_u]$ the postselection success probability, so that the subnormalised state is $\sigma_{K,A}(\rho)=\mu\,\rho_{K,A}$. Let $\eta\in\mathbb R$.
--
--   1. If $\mu_u\le\eta$, the zero operator is an admissible estimate: $\|\sigma_{K,A}(\rho)-0\|_1=\mu\le\eta$.
--   2. If $\mu_u>0$ and the estimates $\hat\rho_{K,A}$ (a density operator) and $\hat\mu$ satisfy $\|\rho_{K,A}-\hat\rho_{K,A}\|_1\le\eta/(2\mu_u)$ and $|\mu-\hat\mu|\le\eta/2$, then the output $\hat\sigma_A=\hat\mu\,\hat\rho_{K,A}$ satisfies
--   $$
--   \|\sigma_{K,A}(\rho)-\hat\sigma_A\|_1\le\mu\|\rho_{K,A}-\hat\rho_{K,A}\|_1+|\mu-\hat\mu|\,\|\hat\rho_{K,A}\|_1\le\mu_u\frac{\eta}{2\mu_u}+\frac\eta2=\eta .
--   $$
--
--   **Formalization Note** The trace norm is `WildeQIT.traceNorm`; its triangle inequality and homogeneity are derived from the platform theorem `BenyOreshkov.AQEC.traceNorm_dual` (variational characterisation over unitaries).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Corollary 2.7, Eqs. (2.18)-(2.19), p.15

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.E218

theorem rescaled_estimate_error {ι : Type} [Fintype ι] [DecidableEq ι] (ρ ρh : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) (hρh : ρh.PosSemidef) (htrh : ρh.trace.re = 1)
    (μ μh μu η : ℝ) (hμ0 : 0 ≤ μ) (hμu : μ ≤ μu) :
    (μu ≤ η → WildeQIT.traceNorm ((μ : ℂ) • ρ - 0) ≤ η) ∧
    (0 < μu → WildeQIT.traceNorm (ρ - ρh) ≤ η / (2 * μu) → |μ - μh| ≤ η / 2 →
      WildeQIT.traceNorm ((μ : ℂ) • ρ - (μh : ℂ) • ρh) ≤ η) := by sorry

end AgnosticTNS.Aux.E218
