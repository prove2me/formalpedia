-- Prove2me | Theorems.hex_e4.hex_32.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_margin_bound_finite
-- name    : FoundationsML.MultiClass.ecoc_loss_decoding_margin_bound_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:56:22.78257+00:00
-- url     : https://prove2.me/theorems/e4323b9c-b5fc-46c1-9cad-4655d446e474
-- title:
--   Margin bound for loss-based ECOC decoding, finite base class (Allwein–Schapire–Singer Thm 3)
-- statement:
--   This is the margin-based generalization bound for loss-based decoding of output codes (Allwein, Schapire and Singer, *Reducing multiclass to binary: a unifying approach for margin classifiers*, JMLR 1:113–141, 2000, Section 5, Theorem 3), proved here for a **finite** class of base hypotheses at a fixed margin $\theta$. Allwein et al. state their theorem for AdaBoost with a class of VC dimension $d$; the finite-class version follows their proof, with the cover replaced by the finite set of sampled averages.
--
--   **Setting.**
--
--   1. $\mathcal D$ is a probability distribution on $X\times Y$, where $Y$ is a finite label set with at least two labels.
--   2. $M\in[-1,1]^{Y\times\ell}$ is a code matrix with $\ell\ge2$ columns.
--   3. $\{h_j:j\in J\}$ is a finite nonempty family of measurable base hypotheses $h_j:X\times\{1,\dots,\ell\}\to\{-1,+1\}$.
--   4. A combined hypothesis is $f(x,s)=\sum_j\alpha_jh_j(x,s)$ with $\alpha_j\ge0$ and $\sum_j\alpha_j=1$.
--
--   For a decoding scale $\eta>0$, write
--   $$
--   \nu_\eta(f,x,r)=-\frac1\eta\ln\Big(\frac1\ell\sum_{s=1}^\ell e^{-\eta M(r,s)f(x,s)}\Big).
--   $$
--   The margin of $(x,y)$ (Allwein et al., Section 5) is
--   $$
--   \operatorname{margin}_\eta(f,x,y)=\frac12\Big(\nu_\eta(f,x,y)-\max_{r\ne y}\nu_\eta(f,x,r)\Big).
--   $$
--   Loss-based decoding with the exponential loss errs on $(x,y)$ only if $\operatorname{margin}_\eta(f,x,y)\le0$.
--
--   **Statement.** Let $S\sim\mathcal D^m$ with $m\ge1$, and let $N\ge1$, $\theta>0$ and $\delta>0$. There is a measurable event $E$ with $\mathcal D^m(E)\ge1-\delta$ such that, for every $S\in E$, every $\eta>0$, and every combined hypothesis $f$,
--   $$
--   \Pr_{\mathcal D}\big[\operatorname{margin}_\eta(f,x,y)\le0\big]\le\Pr_S\big[\operatorname{margin}_\eta(f,x,y)\le\theta\big]+4\ell\,e^{-N\theta^2/32}+\sqrt{\frac{1}{2m}\ln\frac{\lceil8\ln\ell/\theta^2\rceil\,|J|^N}{\delta}}.
--   $$
--
--   The bound holds simultaneously for all decoding scales $\eta$ and all weight vectors. The discretization of $\eta$ (Lemma 4 of Allwein et al.) contributes only the factor $\lceil8\ln\ell/\theta^2\rceil$ inside the logarithm.
--
--   **Formalization Note.** The ceiling is written as $\lceil\ln\ell/(2(\theta/4)^2)\rceil$, the number of grid scales $\eta_i=\ln\ell/(i\theta/4)$ produced by Lemma 4 with $\varepsilon=\theta/4$. The maximum over $r\ne y$ is `Finset.sup'` over `univ.erase y`.
-- source:
--   Allwein, Schapire, Singer, Reducing multiclass to binary: a unifying approach for margin classifiers, JMLR 1:113-141, 2000 (https://www.jmlr.org/papers/v1/allwein00a.html), Section 5, Theorem 3 and its proof (Lemmas 4 and 5), specialized to a finite base-hypothesis class

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset in
theorem ecoc_loss_decoding_margin_bound_finite {X Y J : Type*} [MeasurableSpace X] [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype J] [Nonempty J]
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1)
    (h : J → X → Fin ℓ → ℝ) (hh : ∀ j x s, h j x s = 1 ∨ h j x s = -1)
    (hmeas : ∀ j s, Measurable fun x => h j x s)
    (m N : ℕ) (hm : 0 < m) (hN : 0 < N) (θ : ℝ) (hθ : 0 < θ) (δ : ℝ) (hδ : 0 < δ) :
    let nuS : ℝ → (Fin ℓ → ℝ) → (Fin ℓ → ℝ) → ℝ := fun η Mr F =>
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * F s))))
    let margS : ℝ → (Fin ℓ → ℝ) → Y → ℝ := fun η F y =>
      (1 / 2) * (nuS η (M y) F - (univ.erase y).sup' univ_nontrivial.erase_nonempty
        (fun r => nuS η (M r) F))
    ∃ E : Set (Fin m → X × Y), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ η : ℝ, 0 < η → ∀ α : J → ℝ, (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
        D.real {z | margS η (fun s => ∑ j, α j * h j z.1 s) z.2 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            margS η (fun s => ∑ j, α j * h j (S i).1 s) (S i).2 ≤ θ).card : ℝ) +
          4 * ℓ * Real.exp (-(N * (θ / 4) ^ 2 / 2)) +
          Real.sqrt (Real.log (⌈Real.log ℓ / (2 * (θ / 4) ^ 2)⌉₊ * Fintype.card J ^ N / δ) /
            (2 * m)) := by sorry

end FoundationsML.MultiClass
