-- Prove2me | Theorems.hex_dd.hex_a6.Thm_QCTradeoff_prop_5_1
-- name    : QCTradeoff.prop_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:55.942261+00:00
-- url     : https://prove2.me/theorems/dda6624a-8b7a-51b4-99a6-ca17ba18b170
-- title:
--   Proposition 5.1 — $M(E_1\otimes E_2,R)=\min\{M(E_1,R_1)+M(E_2,R_2):R_1+R_2=R\}$
-- statement:
--   For valid ensembles $E_1,E_2$ and $R\ge0$,
--   $$M(E_1\otimes E_2,R)=\min\{M(E_1,R_1)+M(E_2,R_2):R_1+R_2=R\},$$
--   the minimum over rates $R_1,R_2\ge0$ being attained.
--
--   Differences from the source:
--   - reading: R₁ + R₂ = R (no range for R₁, R₂) → R₁, R₂ ≥ 0; reason: M is a function of nonnegative rates (Eq. (43) with R ≥ 0); the proof (Appendix A.3) takes R₁ = S(A₁ : C) ≥ 0 and R₂ = S(A₂ : C|A₁) ≥ 0
--   - encoding: "min" → IsLeast (the value is attained and is a lower bound); reason: the paper writes min
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 5.1, p. 27

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Proposition 5.1** (arXiv:quant-ph/0204038v1, p. 27). For valid ensembles `E₁`, `E₂` and `R ≥ 0`,
`M(E₁ ⊗ E₂, R) = min {M(E₁, R₁) + M(E₂, R₂) : R₁ + R₂ = R}` (rates `R₁, R₂ ≥ 0`; the minimum is
attained). -/
theorem prop_5_1 {ι₁ ι₂ H₁ H₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype H₁] [DecidableEq H₁]
    [Fintype H₂] [DecidableEq H₂] (E₁ : Ensemble ι₁ H₁) (E₂ : Ensemble ι₂ H₂)
    (hE₁ : E₁.IsValid) (hE₂ : E₂.IsValid) (R : ℝ) (hR : 0 ≤ R) :
    IsLeast {x : ℝ | ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ R₁ + R₂ = R ∧ x = Mfun E₁ R₁ + Mfun E₂ R₂}
      (Mfun (E₁.tensor E₂) R) := by sorry

end QCTradeoff
