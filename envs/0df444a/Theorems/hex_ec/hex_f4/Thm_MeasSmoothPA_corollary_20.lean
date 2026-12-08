-- Prove2me | Theorems.hex_ec.hex_f4.Thm_MeasSmoothPA_corollary_20
-- name    : MeasSmoothPA.corollary_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:40.803405+00:00
-- url     : https://prove2.me/theorems/ecf48249-b469-5a08-8863-6bad377f1d8e
-- title:
--   Corollary 20 — decoupling bound with measured Rényi conditional entropy (139)
-- statement:
--   **Corollary 20.** For all $\alpha\in(1,2]$ and any unitary 2-design on $A=A_1A_2$, and any state $\rho_{AE}$,
--   $$\mathbb E_{U_A}\frac12\Big\|\operatorname{Tr}_{A_2}[\mathcal U_A(\rho_{AE})]-\frac{\mathbb 1_{A_1}}{|A_1|}\otimes\rho_E\Big\|_1\le4^{-\frac{\alpha-1}\alpha}\exp\Big(-\frac{\alpha-1}\alpha\big(H_\alpha^{\mathbb M,\uparrow}(A|E)_\rho+\log|A_2|-\log|A_1|\big)\Big).\tag{139}$$
--
--   **Formalization Note** $H_\alpha^{\mathbb M,\uparrow}(A|E)_\rho=-\inf_{\sigma_E}D_\alpha^{\mathbb M}(\rho_{AE}\|\mathbb 1_A\otimes\sigma_E)$ with a quantum register $A$.
--
--   Differences from the source:
--   - reading: ρ_AE not named in Corollary 20 → any state ρ_AE; reason: Corollary 20 is the consequence of (119), which is stated for any state ρ_AE (p. 32)
--   - encoding: unitary 2-design (117): a probability distribution ν on the unitaries of A with 𝔼_ν U^{⊗2} M (U†)^{⊗2} = 𝔼_Haar U^{⊗2} M (U†)^{⊗2} for every M → IsUnitaryTwoDesign ν: a probability measure on Matrix.unitaryGroup A ℂ with entrywise equal second moments, Haar = published QAdvFew.PoQOracle.Supplement.haarU; reason: same definition; every Borel probability measure is allowed (Haar and finitely supported designs included)
--   - encoding: 𝔼_{U_A} over a unitary 2-design → lower Lebesgue integral ∫⁻ of ENNReal.ofReal(·) against the design ν; reason: the integrand is nonnegative and continuous on the compact unitary group, so this equals the Bochner integral and needs no integrability side condition
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Corollary 20, p. 35

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences
import Definitions.hex_81.hex_75.Def_MeasSmoothPA_CondEntropy
import Definitions.hex_3e.hex_12.Def_MeasSmoothPA_Decoupling

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Corollary 20** (Regula–Tomamichel, arXiv:2603.04493v5, Corollary 20, p. 35). For all
`α ∈ (1, 2]`, any unitary 2-design `ν` on `A = A_1 A_2` and any state `ρ_AE` (139):
`𝔼_{U_A} ½‖Tr_{A_2}[𝒰_A(ρ_AE)] - 𝟙_{A_1}/|A_1| ⊗ ρ_E‖₁
  ≤ 4^{-(α-1)/α} exp(-(α-1)/α (H_α^{𝕄,↑}(A|E)_ρ + log|A_2| - log|A_1|))`,
with `H_α^{𝕄,↑}(A|E)_ρ = -inf_{σ_E} D_α^𝕄(ρ_AE‖𝟙_A ⊗ σ_E)` (quantum `A`). -/
theorem corollary_20 {A₁ A₂ E : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype E] [DecidableEq E] (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (ν : Measure (Matrix.unitaryGroup (A₁ × A₂) ℂ)) (hν : IsUnitaryTwoDesign ν)
    (ρ : Matrix ((A₁ × A₂) × E) ((A₁ × A₂) × E) ℂ) (hρ : IsState ρ) :
    ∫⁻ U, ENNReal.ofReal ((1 / 2) * traceNorm
        (ptraceA2 (unitaryAct (U : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ρ) -
          ((Fintype.card A₁ : ℂ)⁻¹ • (1 : Matrix A₁ A₁ ℂ)) ⊗ₖ ptraceFst ρ)) ∂ν ≤
      ENNReal.ofReal ((4 : ℝ) ^ (-(α - 1) / α)) *
        EReal.exp (-(((α - 1) / α : ℝ) : EReal) *
          (HαMup α ρ + ((Real.log (Fintype.card A₂) : ℝ) : EReal) -
            ((Real.log (Fintype.card A₁) : ℝ) : EReal))) := by sorry

end MeasSmoothPA
