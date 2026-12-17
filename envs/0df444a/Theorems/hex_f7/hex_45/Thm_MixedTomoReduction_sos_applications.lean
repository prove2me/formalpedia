-- Prove2me | Theorems.hex_f7.hex_45.Thm_MixedTomoReduction_sos_applications
-- name    : MixedTomoReduction.sos_applications
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:35.907863+00:00
-- url     : https://prove2.me/theorems/f745603a-6612-5840-8b80-7523ece55fc8
-- title:
--   Properties of $\mathrm{SoS}(d)$ used by Applications 1–3
-- statement:
--   Let $L\in\mathrm{SoS}(d)$, i.e. $L$ is a nonnegative linear combination of terms $X\otimes X$ with $X$ Hermitian. Then:
--
--   1. $\operatorname{tr}(\mathrm{SWAP}\cdot L)\ge0$ (Application 1: $\operatorname{tr}(\mathrm{SWAP}\cdot X\otimes X)=\operatorname{tr}(X^2)\ge0$);
--   2. $\operatorname{tr}(O\otimes O\cdot L)\ge0$ for every observable (Hermitian) $O$ (Application 2: $\operatorname{tr}(OX)^2\ge0$);
--   3. $\operatorname{tr}(O_1\otimes O_2\cdot L)=\operatorname{tr}(O_2\otimes O_1\cdot L)$ for all observables $O_1,O_2$, and $\operatorname{tr}(Q^\dagger\otimes Q\cdot L)\ge0$ for every matrix $Q$ (Application 3: $|\operatorname{tr}(QX)|^2\ge0$).
--
--   These are exactly the properties of the term $\mathrm{Lower}_\rho$ that the tomography-with-limited-entanglement, shadow-tomography and metrology applications of [PSW25] need, so those applications carry over to $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$.
--
--   **Formalization Note** "$z\ge0$" for a complex number means that $z$ is real and nonnegative.
--
--   Differences from the source:
--   - reading: the properties argued for Lower_ρ term by term (X ⊗ X, X Hermitian) → stated for every L ∈ SoS(d); reason: the paper derives them from membership in SoS(d) alone; Lower_ρ ∈ SoS(d) is the instance used
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, pp. 11–12, Section 1.2.4 (Applications 1–3)

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Section 1.2.4 (pp. 11–12): the properties of `Lower ∈ SoS(d)` used by Applications 1–3.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem sos_applications (d : ℕ) (L : Op (Word (Fin d) 2)) (hL : L ∈ SoS (Fin d)) :
    0 ≤ (swapOp (Fin d) * L).trace ∧
    (∀ O : Op (Fin d), O.IsHermitian → 0 ≤ (tensor2 O O * L).trace) ∧
    (∀ O₁ O₂ : Op (Fin d), O₁.IsHermitian → O₂.IsHermitian →
      (tensor2 O₁ O₂ * L).trace = (tensor2 O₂ O₁ * L).trace) ∧
    (∀ Q : Op (Fin d), 0 ≤ (tensor2 Qᴴ Q * L).trace) := by sorry

end MixedTomoReduction
