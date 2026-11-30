-- Prove2me | Theorems.hex_f4.hex_d5.Thm_FoundationsML_MultiClass_margin_bound_eq8_asymptotics_eq9
-- name    : FoundationsML.MultiClass.margin_bound_eq8_asymptotics_eq9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:20:17.631452+00:00
-- url     : https://prove2.me/theorems/f4d5f2a0-875b-5599-bd3a-ff6579bd07cd
-- title:
--   Asymptotics of the margin bound: Eq. (8) $=\sqrt{2\ln m\ln|\mathcal H|/(m\theta^2)}+O(1/\sqrt m)$ (Schapire et al., Eq. (9))
-- statement:
--   This is Eq. (9) of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, Section 2.2, p. 8). It gives the asymptotic size of the deviation terms in the margin bound (8) for voting over a finite base class, when the confidence $\delta$ and the margin $\theta$ are fixed and the sample size $m$ grows.
--
--   **Setting.** Let $|\mathcal H|=K\ge2$, $\theta>0$ and $\delta>0$. For a sample size $m$ put
--   $$
--   N(m)=\Big\lceil\frac4{\theta^2}\ln\frac m{\ln K}\Big\rceil ,
--   $$
--   the choice made in the proof of Theorem 1. The deviation terms of Eq. (8) are
--   $$
--   B(m)=2e^{-N(m)\theta^2/8}+\sqrt{\frac1{2m}\ln\frac{N(m)(N(m)+1)^2K^{N(m)}}{\delta}} .
--   $$
--
--   **Statement.** As $m\to\infty$,
--   $$
--   B(m)=\sqrt{\frac{2\ln m\,\ln K}{m\theta^2}}+O\Big(\frac1{\sqrt m}\Big),
--   $$
--   and in particular
--   $$
--   B(m)=\sqrt{\frac{2\ln m\,\ln K}{m\theta^2}}+o\Big(\sqrt{\frac{\ln m}m}\Big),
--   $$
--   which is the form stated in the paper.
--
--   The leading term $\sqrt{2\ln m\ln|\mathcal H|/(m\theta^2)}$ is the practical size of the margin bound; the paper compares it with Eq. (8) in its Figure 3. The first form shows that the remainder is in fact $O(1/\sqrt m)$, not merely $o(\sqrt{\ln m/m})$.
--
--   **Formalization Note.** The sample size is a natural number $m\to\infty$ (`atTop`), and the asymptotic statements are Mathlib's `IsBigO` and `IsLittleO` for the difference between $B(m)$ and the leading term.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 2.2 'Discussion of the bound', Eq. (9), p. 8 (with delta, theta fixed and N = ceil((4/theta^2) ln(m/ln|H|)), the second and third terms of Eq. (8) equal sqrt(2 ln m ln|H| /(m theta^2)) + o(sqrt(ln m / m)))

import Mathlib

namespace FoundationsML.MultiClass

open Filter Asymptotics in
theorem margin_bound_eq8_asymptotics_eq9 (K : ℕ) (hK : 2 ≤ K) (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) :
    let N : ℕ → ℕ := fun m => ⌈4 / θ ^ 2 * Real.log (m / Real.log K)⌉₊
    let F : ℕ → ℝ := fun m => 2 * Real.exp (-(N m * θ ^ 2 / 8)) +
      Real.sqrt (Real.log (N m * (N m + 1) ^ 2 * (K : ℝ) ^ N m / δ) / (2 * m)) -
      Real.sqrt (2 * Real.log m * Real.log K / (m * θ ^ 2))
    F =O[atTop] (fun m : ℕ => 1 / Real.sqrt m) ∧
    F =o[atTop] (fun m : ℕ => Real.sqrt (Real.log m / m)) := by sorry

end FoundationsML.MultiClass
