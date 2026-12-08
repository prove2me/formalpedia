-- Prove2me | Theorems.hex_de.hex_fa.Thm_RenyiCMI_proposition_8
-- name    : RenyiCMI.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:24.50311+00:00
-- url     : https://prove2.me/theorems/defa9724-e17b-552f-9b11-c71c3e4a3946
-- title:
--   Proposition 8 (corrected: for $\alpha>1$ assumes $\operatorname{supp}\sigma^*_{BC}\subseteq\operatorname{supp}\rho_{BC}$): closed form (5.13) of $I_\alpha(A;B|C)_\rho$
-- statement:
--   Let $\rho_{ABC}$ be a state and $\alpha\in(0,1)\cup(1,\infty)$, with $\alpha<1$, or $\alpha>1$ and $\operatorname{supp}Y_\alpha\subseteq\operatorname{supp}\rho_{BC}$ for the operator $Y_\alpha=\operatorname{Tr}_A\{\rho_C^{\frac{\alpha-1}2}\rho_{AC}^{\frac{1-\alpha}2}\rho_{ABC}^\alpha\rho_{AC}^{\frac{1-\alpha}2}\rho_C^{\frac{\alpha-1}2}\}$ of (A.2) (so $\operatorname{supp}\sigma^*_{BC}\subseteq\operatorname{supp}\rho_{BC}$; this holds e.g. when $\rho_{BC}$ is positive definite). Then
--   $$I_\alpha(A;B|C)_\rho=\tfrac{\alpha}{\alpha-1}\log\operatorname{Tr}\big(\rho_C^{\frac{\alpha-1}2}\operatorname{Tr}_A\{\rho_{AC}^{\frac{1-\alpha}2}\rho_{ABC}^\alpha\rho_{AC}^{\frac{1-\alpha}2}\}\rho_C^{\frac{\alpha-1}2}\big)^{1/\alpha}.\qquad(5.13)$$
--
--   Differences from the source:
--   - correction: (5.13) for every state ρ_ABC and α ∈ (0,1) ∪ (1,∞) → (5.13) under the premise "α < 1, or α > 1 and supp Y_α ⊆ supp ρ_BC", Y_α = Tr_A{ρ_C^{(α−1)/2} ρ_AC^{(1−α)/2} ρ_ABC^α ρ_AC^{(1−α)/2} ρ_C^{(α−1)/2}} the operator of (A.2) (sigmaStarCore); reason: for α > 1 a feasible σ_BC may be supported on supp ρ_BC alone; minimizing over such σ gives α/(α−1) log Tr(P Y_α P)^{1/α} with P the support projection of ρ_BC, and by Cauchy interlacing Tr(P Y_α P)^{1/α} < Tr Y_α^{1/α} exactly when supp Y_α ⊄ supp ρ_BC, so (5.13) fails exactly then; counterexample: the marginal ψ_ABC of a random pure state on 2×3×3×2 (ψ_BC of rank 4 < 9, ψ_AD positive definite): at α = 1.2, 1.5, 2, 3 a feasible σ_BC supported on supp ψ_BC gives Δ_α(ψ_ABC, ψ_AC, ψ_C, σ_BC) below I_α(B;A|D)_ψ by up to 0.024, 0.085, 0.34, 0.90 (DISPROOF.md); for α < 1 the supremum of Tr Y σ^{1−α} is approached by feasible σ and (5.13) holds — excluded cases: α > 1 with supp Y_α ⊄ supp ρ_BC
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 8, p. 15 (PDF 15)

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

/-- **Proposition 8** (arXiv:1403.6102v6, p. 15, Eq. (5.13)), corrected for `α > 1`. For
`α ∈ (0,1) ∪ (1,∞)` with `α < 1`, or `α > 1` and `supp σ*_BC ⊆ supp ρ_BC` (the support of the
operator `Tr_A{ρ_C^{(α−1)/2} ρ_AC^{(1−α)/2} ρ_ABC^α ρ_AC^{(1−α)/2} ρ_C^{(α−1)/2}}` of (A.2) lies in
the support of `ρ_BC`; this holds e.g. when `ρ_BC` or `ρ_ABC` is positive definite),
`I_α(A;B|C)_ρ = α/(α−1) log Tr(ρ_C^{(α−1)/2} Tr_A{ρ_AC^{(1−α)/2} ρ_ABC^α ρ_AC^{(1−α)/2}} ρ_C^{(α−1)/2})^{1/α}`. -/
theorem proposition_8 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1) (hcorr : α < 1 ∨ suppLE (sigmaStarCore ρ α) (margBC ρ)) :
    renyiCMI ρ α = closedForm ρ α := by sorry

end RenyiCMI
