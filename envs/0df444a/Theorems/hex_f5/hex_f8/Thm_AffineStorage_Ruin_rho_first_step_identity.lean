-- Prove2me | Theorems.hex_f5.hex_f8.Thm_AffineStorage_Ruin_rho_first_step_identity
-- name    : AffineStorage.Ruin.rho_first_step_identity
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-12T03:03:55.892395+00:00
-- url     : https://prove2.me/theorems/f5f8ca8a-c30c-5c84-9575-ee8c231dd56a
-- title:
--   First-step renewal identity for the ruin function $\varrho$: condition on the first claim/up-jump epoch, fold the Exp($\nu$) horizon by memorylessness
-- statement:
--   Let $\varrho(x)=\mathbb{E}\big[e^{-\alpha\tau_x+\beta X_{\tau_x}-\gamma X_{\tau_x-}}\,
--   \mathbf{1}\{\tau_x<T_\nu\}\mid X_0=x\big]$ be the ruin function of the affine storage model
--   (Boxma–Mandjes 2021, §2.2), where $T_\nu\sim\mathrm{Exp}(\nu)$ is an independent horizon.
--   Condition on the **first event** of the two independent Poisson streams: the first claim epoch
--   $T^-_0$ with claim size $D\sim d$, or the first up-jump epoch $T^+_0$ with size $U\sim\mathrm{Exp}(\mu)$.
--   Between $0$ and $T_1:=\min(T^+_0,T^-_0)$ the surplus follows the jump-free flow
--   $\ell_x(t)=xe^{rt}+\frac pr(e^{rt}-1)>0$, so ruin cannot occur before $T_1$. By the independence
--   and i.i.d. structure of the primitives (the regeneration property of the closed-form process),
--   after the first event the process restarts from the post-event level, driven by the
--   one-step-shifted primitives $(Z_{i,n})_{n\ge 1}$, whose ruin function is $\varrho^{\mathrm{sh}}$.
--   Since $T_\nu$ is independent of the process, its memorylessness folds the shared horizon into the
--   factor $e^{-(\alpha+\nu)T_1}$, giving the exact identity
--
--   $$\varrho(x)=\mathbb{E}\Big[\mathbf{1}\{T^-_0<T^+_0\}\big(\mathbf{1}\{D\ge L\}\,
--   e^{-(\alpha+\nu)T^-_0}e^{\beta(L-D)-\gamma L}+\mathbf{1}\{D<L\}\,e^{-(\alpha+\nu)T^-_0}\,
--   \varrho^{\mathrm{sh}}(L-D)\big)\Big]$$
--   $$+\ \mathbb{E}\Big[\mathbf{1}\{T^+_0<T^-_0\}\,e^{-(\alpha+\nu)T^+_0}\,\varrho^{\mathrm{sh}}(L'+U)\Big],
--   \qquad L=\ell_x(T^-_0),\ L'=\ell_x(T^+_0),$$
--
--   where in the Lean statement $\varrho^{\mathrm{sh}}$ is `rho` applied to the shifted basis
--   `Basis.mk B.P (fun k => B.Z (k.1, k.2+1))`. The tie case $T^-_0=T^+_0$ (a null set) is assigned
--   to the claim branch; a claim of size exactly $L$ is counted as ruin ($X_{T^-_0}=0$), which agrees
--   with both formulas. This identity is the probabilistic core from which the integro-differential
--   equation (4) follows by infinitesimal conditioning; it contains no derivative and no
--   claim-size integrals outside the expectation.
--
--   ## Formalization Note
--   All identifiers come from `Definitions.Def_AffineStorage_Ruin_Model` (`Params.Standing`, `Basis`,
--   `IsValid`, `rho`, `tau`, `Tup`, `Tdown`, `Z`) plus Mathlib. The proof requires the measurability
--   layer for `tau`/`payoff` (rational-infimum reformulation via a.s. path regularity), the epoch
--   re-indexing (regeneration) identities, validity of the shifted basis, and Tonelli for the
--   nonnegative integrands.
-- source:
--   Boxma & Mandjes (2021), Affine storage and insurance risk models, Math. Oper. Res. 46(4), §2.2 eq. (4), p. 1285 — child reduction of AffineStorage.Ruin.lemma_1

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology

namespace AffineStorage.Ruin

/-- First-step renewal identity for the ruin function `ϱ`: condition on the first event
(the first claim epoch `T⁻₀` or the first up-jump epoch `T⁺₀`), fold the Exp(ν) horizon into
the factor `e^{-(α+ν)T₁}` by memorylessness, and express the continuation branches through the
ruin function of the one-step-shifted basis `Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))`.
The tie case `T⁻₀ = T⁺₀` (a null set, the streams have continuous independent laws) is assigned
to the claim branch, and a claim of size exactly equal to the pre-jump level is counted as ruin
(`X_{T⁻₀} = 0`), which is consistent with both formulas. -/
theorem rho_first_step_identity (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) (x : ℝ) (hx : 0 < x) :
    rho B P x =
      ∫ ω, (if B.Tdown 0 ω ≤ B.Tup 0 ω then
              let T1 := B.Tdown 0 ω
              let L := x * Real.exp (P.r * T1) + P.p / P.r * (Real.exp (P.r * T1) - 1)
              let D := B.Z (3, 0) ω
              if L ≤ D then
                Real.exp (-(P.α + P.ν) * T1) * Real.exp (P.β * (L - D) - P.γ * L)
              else
                Real.exp (-(P.α + P.ν) * T1)
                  * rho (Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))) P (L - D)
            else
              let T1 := B.Tup 0 ω
              let L := x * Real.exp (P.r * T1) + P.p / P.r * (Real.exp (P.r * T1) - 1)
              let U := B.Z (2, 0) ω
              Real.exp (-(P.α + P.ν) * T1)
                * rho (Basis.mk B.P (fun k => B.Z (k.1, k.2 + 1))) P (L + U))
      ∂B.P := by sorry

end AffineStorage.Ruin
