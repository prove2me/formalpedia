-- Prove2me | Theorems.hex_fd.hex_56.Thm_FoundationsML_ModelSelection_cv_versus_srm_factor_three_bound
-- name    : FoundationsML.ModelSelection.cv_versus_srm_factor_three_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:15:38.84733+00:00
-- url     : https://prove2.me/theorems/fd56b40b-4609-541f-8277-de3b4570007e
-- title:
--   Fast-rate Theorem 4.4: $R(h_{\mathrm{CV}})\le3R(h_{\mathrm{SRM}})+O(\log(k/\delta)/m_2)$
-- statement:
--   A fast-rate counterpart of Theorem 4.4, which compares the hypothesis selected by cross-validation with the one returned by structural risk minimization (SRM) on the training part of the sample.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and $k\ge1$, let $h_{S_1,k}$ be a hypothesis depending only on $S_1$ (for instance the ERM solution over $H_k$), whose disagreement set with $c$ is measurable. Let $k_{\mathrm{srm}}(S_1)$ be any index depending only on $S_1$ (for instance the SRM index), and let $k_{\mathrm{cv}}(S_1,S_2)\ge1$ be an index whose validation error is no larger than that of $h_{S_1,k_{\mathrm{srm}}(S_1)}$:
--   $$\widehat R_{S_2}\big(h_{S_1,k_{\mathrm{cv}}}\big)\le\widehat R_{S_2}\big(h_{S_1,k_{\mathrm{srm}}}\big).$$
--   This holds in particular for the cross-validation rule (4.7), $h_{\mathrm{CV}}=\operatorname{argmin}_{k\ge1}\widehat R_{S_2}(h_{S_1,k})$. Write $R(h)$ for the generalization error. Then for every $\delta>0$, with probability at least $1-\delta$ over $(S_1,S_2)$,
--   $$R\big(h_{S_1,k_{\mathrm{cv}}}\big)\le3\,R\big(h_{S_1,k_{\mathrm{srm}}}\big)+\frac{2}{m_2}\log\frac{\pi^2k_{\mathrm{cv}}^2}{3\delta}+\frac{4}{m_2}\log\frac2\delta .$$
--
--   Theorem 4.4 of the book bounds $R(h_{\mathrm{CV}})-R(h_{\mathrm{SRM}})$ by terms of order $\sqrt{\log(k\,/\delta)/m_2}$. Here the comparison is multiplicative, with constant $3$, and the deviation terms are of order $\log(k/\delta)/m_2$. When the SRM hypothesis has small error, this is a much faster rate. As in the book, the proof conditions on $S_1$: the CV hypothesis is controlled uniformly over $k$ with weights $1/k^2$, and the SRM hypothesis is a single fixed hypothesis.
--
--   **Formalization Note.** The probability of the joint event is the outer measure under $D^{m_1}\otimes D^{m_2}$; no measurability in $S_1$ or of the selection rules is assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Theorem 4.4 and eq. (4.7) (cross-validation vs. SRM) and the proof of Proposition 4.3 (conditioning on S1, weights 1/k^2), pp. 68-70; exponential-moment (Chernoff) bound of Appendix D in place of Hoeffding's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate ("factor-three") version of Theorem 4.4 (cross-validation versus SRM)
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
Theorem 4.4, eq. (4.7) and their proofs, pp. 69-70): if the cross-validation index `kcv` has validation
error no larger than that of the SRM index `ksrm` (which depends on `S₁` only), then with probability at
least `1 − δ`, `R(h_cv) ≤ 3 R(h_srm) + 2 log(π² kcv² / (3δ))/m₂ + 4 log(2/δ)/m₂`. -/
theorem cv_versus_srm_factor_three_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (ksrm : (Fin m1 → X) → ℕ) (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkcv1 : ∀ S1 S2, 1 ≤ kcv S1 S2)
    (hkcv : ∀ S1 S2, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 (ksrm S1)))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            3 * GeneralizationError D c (g p.1 (ksrm p.1)) +
            2 * Real.log (Real.pi ^ 2 * (kcv p.1 p.2 : ℝ) ^ 2 / (3 * δ)) / m2 +
            4 * Real.log (2 / δ) / m2}).toReal := by sorry

end FoundationsML.ModelSelection
