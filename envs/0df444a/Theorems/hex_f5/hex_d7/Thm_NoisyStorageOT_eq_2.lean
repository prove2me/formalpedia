-- Prove2me | Theorems.hex_f5.hex_d7.Thm_NoisyStorageOT_eq_2
-- name    : NoisyStorageOT.eq_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:15.955354+00:00
-- url     : https://prove2.me/theorems/f5d71028-e028-50da-a714-b94975c65a68
-- title:
--   Eq. (2): $d(X|\rho_{ED})=d(X|\rho_E)$ for $\rho_{XED}=\rho_{XE}\otimes\rho_D$
-- statement:
--   Let $\rho_{XE}$ be a cq-state with finite $\mathcal X$ and finite-dimensional $E$, given by its blocks $\sigma_x=P_X(x)\rho^x_E$, and let $\rho_D$ be a density operator on a finite-dimensional system $D$. For the cq-state $\rho_{XED}=\rho_{XE}\otimes\rho_D$, whose blocks are $\sigma_x\otimes\rho_D$,
--   $$d(X|\rho_{ED})=d(X|\rho_E).$$
--
--   Differences from the source:
--   - encoding: cq-state $\rho_{XE}=\sum_xP_X(x)|x\rangle\langle x|\otimes\rho^x_E$ → its blocks $\sigma_x=P_X(x)\rho^x_E$ ($\succeq0$, total trace 1); reason: the same object; no division at zero-probability outcomes
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Eq. (2) (p. 2)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_2c.hex_c5.Def_NoisyStorageOT_CQ

/-!
# NoisyStorageOT.eq_2

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Eq. (2) (p. 2).

"A simple property of the non-uniformity which follows from its definition is that
`d(X|ρ_{ED}) = d(X|ρ_E)` (2) for any cq-state of the form `ρ_{XED} = ρ_{XE} ⊗ ρ_D`."

The blocks of `ρ_{XED}` are `σ x ⊗ ρ_D` on `E ⊗ D`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem eq_2 {𝒳 E D : Type} [Fintype 𝒳] [DecidableEq 𝒳] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] (σ : 𝒳 → Matrix E E ℂ) (hσ : IsCQState σ)
    (ρD : Matrix D D ℂ) (hρD : WildeQIT.IsDensityOperator ρD) :
    nonUniformity (fun x => σ x ⊗ₖ ρD) = nonUniformity σ := by sorry

end NoisyStorageOT
