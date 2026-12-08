-- Prove2me | Theorems.hex_f5.hex_98.Thm_RenyiCMI_theorem_9
-- name    : RenyiCMI.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:07.418721+00:00
-- url     : https://prove2.me/theorems/f5989d55-3e43-5afd-89ac-7eb260036f0f
-- title:
--   Theorem 9: $\Delta_\alpha\to\Delta$ as $\alpha\to1$ under the support condition (4.3), all six orderings
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be states with $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}\tau_{AC}\cap\operatorname{supp}\theta_{BC}\cap\operatorname{supp}\omega_C$ (4.3). Then for each of the six orderings (5.3), (5.7)-(5.11),
--   $$\lim_{\alpha\to1}\Delta_\alpha=\Delta(\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C)=\operatorname{Tr}\rho_{ABC}[\log\rho_{ABC}-\log\tau_{AC}-\log\theta_{BC}+\log\omega_C],\qquad(5.14)$$
--   the limit being two-sided ($\alpha\ne1$).
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: lim_{α→1} → Tendsto … (𝓝[≠] 1) (𝓝 …) in EReal; reason: the paper's limit is two-sided with α ≠ 1; the limit value is real
--   - reading: right side of (5.14)/(6.14) printed as Δ(ρ_ABC, τ_AC, ω_C, θ_BC), in the argument order of Δ_α → Δ of (4.1) with its own argument order, delta ρ τ θ ω = Tr ρ[log ρ − log τ − log θ + log ω]; reason: (4.1) defines Δ(ρ, τ_AC, θ_BC, ω_C), whose value does not depend on a listing; the proof's (5.20) evaluates exactly these log terms
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Theorem 9, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Theorem 9** (arXiv:1403.6102v6, p. 15, Eq. (5.14)). For states `ρ_ABC, τ_AC, θ_BC, ω_C` obeying
the support condition (4.3), `Δ_α → Δ(ρ_ABC, τ_AC, θ_BC, ω_C)` of (4.1) as `α → 1` (two-sided),
for each of the six orderings (5.3), (5.7)-(5.11). -/
theorem theorem_9 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hsupp : SuppCond ρ τ θ ω) :
    ∀ o : Ordering, Tendsto (fun α => deltaα o ρ τ ω θ α) (𝓝[≠] 1)
      (𝓝 ((delta ρ τ θ ω : ℝ) : EReal)) := by sorry

end RenyiCMI
