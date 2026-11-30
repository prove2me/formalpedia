-- Prove2me | Theorems.hex_de.hex_19.Thm_FoundationsML_MultiClass_margin_bound_multiclass_measurable_suprema
-- name    : FoundationsML.MultiClass.margin_bound_multiclass_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:22:15.685662+00:00
-- url     : https://prove2.me/theorems/de1958cd-4335-55b5-8337-64bd9e218454
-- title:
--   Theorem 9.2 under the book's measurability assumption on suprema
-- statement:
--   This is Theorem 9.2 (the margin bound for multi-class classification) under the book's standing measurability assumption on suprema over function classes.
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, let $D$ be a probability distribution on $\mathcal X$, let $f:\mathcal X\to\mathcal Y$ be a measurable target labeling, and let $H$ be a bounded family of scoring functions $h:\mathcal X\times\mathcal Y\to\mathbb R$ whose sections $x\mapsto h(x,y)$ are measurable. Fix $m\ge1$ and $\rho>0$. Write $\Phi_\rho$ for the margin loss, $\rho_h$ for the margin, and $L_h(x)=\Phi_\rho(\rho_h(x,f(x)))$. Assume that the following suprema over $H$ are measurable functions of the samples:
--
--   1. the empirical Rademacher complexity $S\mapsto\widehat{\mathfrak R}_S(\Pi_1(H))$;
--   2. the uniform deviation $S\mapsto\sup_{h\in H}\bigl(\mathbb E_D[L_h]-\widehat R_{S,\rho}(h)\bigr)$;
--   3. the ghost-sample supremum $(S,S')\mapsto\sup_{h\in H}\frac1m\sum_{i=1}^m\bigl(L_h(x_i')-L_h(x_i)\bigr)$;
--   4. for every sign vector $\sigma\in\{\pm1\}^m$, the supremum $S\mapsto\sup_{h\in H}\frac1m\sum_{i=1}^m\sigma_iL_h(x_i)$.
--
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, for all $h\in H$:
--   $$
--   R(h)\le\widehat R_{S,\rho}(h)+\frac{4k}{\rho}\,\mathfrak R_m(\Pi_1(H))+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   The book states Theorem 9.2 under footnote 3 on p. 30: "We assume implicitly that the supremum over the family G in this definition is measurable and in general will adopt the same assumption throughout this book for other suprema over a class of functions." Hypotheses 2–4 are exactly the suprema that the book's proof (Theorem 3.3 applied to the class $\{\Phi_\rho\circ\rho_{\theta,h}\}$) treats as measurable. The mission's goal statement `margin_bound_multiclass_v2` assumes only hypothesis 1. For arbitrary uncountable $H$, the uniform deviation in 2 can fail to be measurable even when 1 holds, and the probability is then an outer measure.
--
--   **Formalization Note.** Suprema are real `sSup`s over the image of $H$. The probability is the (outer) product measure of the good set, as in the goal statement. $\widehat R_{S,\rho}$, $R$ and $\mathfrak R_m$ are the platform's `EmpiricalMarginLoss`, `GeneralizationError` and `RademacherComplexity`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 217 (PDF p. 234), Theorem 9.2, eq. (9.10), under the standing assumption of footnote 3, p. 30 (PDF p. 47): 'We assume implicitly that the supremum over the family G in this definition is measurable and in general will adopt the same assumption throughout this book for other suprema over a class of functions.'

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass
theorem margin_bound_multiclass_measurable_suprema
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΦ : Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)))
    (hghost : Measurable (fun Z : (Fin m → X) × (Fin m → X) => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
        MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
