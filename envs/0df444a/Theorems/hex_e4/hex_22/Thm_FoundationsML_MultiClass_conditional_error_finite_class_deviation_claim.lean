-- Prove2me | Theorems.hex_e4.hex_22.Thm_FoundationsML_MultiClass_conditional_error_finite_class_deviation_claim
-- name    : FoundationsML.MultiClass.conditional_error_finite_class_deviation_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:05.976479+00:00
-- url     : https://prove2.me/theorems/e4226844-bfe3-563f-8a7f-c945dc2f6d00
-- title:
--   Local uniform convergence for finite classes, as printed (Kearns–Mansour 1998, Lemma 1; false)
-- statement:
--   This records Lemma 1 of Kearns and Mansour, *A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization* (ICML 1998), exactly as printed. **The statement is false.** The corrected version is `conditional_error_finite_class_two_sided_deviation`.
--
--   Let $S=(Z_1,\dots,Z_m)$ be a sample of independent random examples with common distribution $D$ on $\mathcal Z$. Let $C$ be a finite class of measurable conditioning events and $H$ a finite class of hypotheses, given by measurable error sets $E_h$. With $m_c=|\{i:Z_i\in c\}|$, $\epsilon_c(h)=D(c\cap E_h)/D(c)$ and $\hat\epsilon_c(h)=|\{i:Z_i\in c\cap E_h\}|/m_c$, the printed lemma asserts that for every $\delta\in(0,1]$,
--   $$
--   \Pr_S\left[\exists c\in C,\ h\in H:\ m_c>0\ \text{ and }\ |\epsilon_c(h)-\hat\epsilon_c(h)|\ge\sqrt{\frac{\log|C|+\log|H|+\log(1/\delta)}{m_c}}\right]\le\delta .
--   $$
--
--   The source's proof uses the bound $\Pr[|\epsilon_c(h)-\hat\epsilon_c(h)|\ge\alpha]\le e^{-\alpha^2m_c}$, which fails when $\alpha^2m_c$ is small. A counterexample: one conditioning event $c=\mathcal Z$, one hypothesis with error probability $1/2$, a single example ($m=1$) and $\delta=9/10$. The deviation is always $1/2\ge\sqrt{\ln(10/9)}\approx0.325$, so the event has probability $1>\delta$. With base-2 logarithms the threshold is $\approx0.39$, and the counterexample still applies.
--
--   **Formalization Note** Logarithms are natural. The types are in `Type` so that the negation can be instantiated.
-- source:
--   Kearns and Mansour, A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization, ICML 1998, https://www.cis.upenn.edu/~mkearns/papers/pruning.pdf, Section 4, Lemma 1, eq. (5), p. 8

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset in
theorem conditional_error_finite_class_deviation_claim {Ω 𝒵 𝒞 ℋ : Type} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Fintype 𝒞] [Fintype ℋ]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (Z : Fin m → Ω → 𝒵)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (D : Measure 𝒵) [IsProbabilityMeasure D]
    (hD : ∀ i, P.map (Z i) = D)
    (cond : 𝒞 → Set 𝒵) (hcond : ∀ c, MeasurableSet (cond c))
    (err : ℋ → Set 𝒵) (herr : ∀ h, MeasurableSet (err h))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P {ω | ∃ c h, 0 < ∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω) ∧
        Real.sqrt ((Real.log (Fintype.card 𝒞) + Real.log (Fintype.card ℋ) + Real.log (1 / δ)) /
          (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω))) ≤
        |D.real (cond c ∩ err h) / D.real (cond c) -
          (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω) *
              (err h).indicator (fun _ => (1 : ℝ)) (Z i ω)) /
            (∑ i, (cond c).indicator (fun _ => (1 : ℝ)) (Z i ω))|} ≤ ENNReal.ofReal δ := by sorry

end FoundationsML.MultiClass
