-- Prove2me | Theorems.hex_f4.hex_1d.Thm_EthierKurtz_SMI_coupling_of_fidi_modulus_tail
-- name    : EthierKurtz.SMI.coupling_of_fidi_modulus_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:40:38.304811+00:00
-- url     : https://prove2.me/theorems/f41dedf9-0abf-5d72-bb6e-bfc0ffedfc1d
-- title:
--   Skorohod coupling on $[0,\infty)$ from fidi convergence, equicontinuity and tail control
-- statement:
--   Let $(X_n)$ be real càdlàg processes on $(\Omega,P)$ with $X_n(0)=0$ and $X_n(t)/(1+t)^2\to0$ a.s. for each $n$, satisfying, for some $v\ge0$:
--
--   1. finite-dimensional convergence of $(X_n(t_i))_i$ to the centered Gaussian law with covariance $v\min(t_i,t_j)$;
--   2. asymptotic equicontinuity on every compact interval $[0,T]$;
--   3. uniform tail control: for $\varepsilon,\eta>0$ there are $T,N$ with $P(\exists t\ge T:|X_n(t)|\ge\varepsilon(1+t)^2)\le\eta$ for $n\ge N$.
--
--   Let $W$ on $(\Omega',P')$ be a process with continuous paths, $W_0=0$, $W_t/(1+t)^2\to0$ everywhere and Gaussian finite-dimensional laws with covariance $v\min(s,t)$. Then $X_n$ converges to $W$ in the coupling sense `CouplingConverges` of Bell–Williams: on a common probability space there are copies $Y_n$ of $X_n$ (for all large $n$) with càdlàg paths and a copy $Y$ of $W$ such that almost surely
--   $$\sup_{0\le s\le t}|Y_n(s)-Y(s)|\to0\qquad\text{for every }t\ge0 .$$
--
--   The proof compactifies time via $s=t/(1+t)$ and applies weak convergence in the Skorohod space $D[0,1]$ together with the Skorohod representation.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 3, Theorems 7.8, 10.2 and 1.8; Bell & Williams (2001) path-space conventions

import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem coupling_of_fidi_modulus_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t))
    (hcadlag : ∀ n ω, (∀ t, ContinuousWithinAt (fun s => X n s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X n s ω) (𝓝[<] t) (𝓝 a))
    (hzero : ∀ n ω, X n 0 ω = 0)
    (hgrowth : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X n t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))
    (v : ℝ) (hv : 0 ≤ v)
    (hfidi : ∀ (q : ℕ) (t : Fin q → ℝ≥0),
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => X n (t i) ω)) atTop
        id (fun _ => P)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
          (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j))))
    (hmod : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |X n s ω - X n t ω|} ≤ ENNReal.ofReal η)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |X n t ω|} ≤ ENNReal.ofReal η)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω' → ℝ) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (fun t => W t ω))
    (hW0 : ∀ ω, W 0 ω = 0)
    (hWg : ∀ ω, Tendsto (fun t : ℝ≥0 => W t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))
    (hWlaw : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j))) :
    BellWilliams2001.ThresholdPolicy.CouplingConverges P P'
      (fun n ω (t : ℝ) => fun _ : Fin 1 => X n t.toNNReal ω)
      (fun ω (t : ℝ) => fun _ : Fin 1 => W t.toNNReal ω) := by
  sorry

end EthierKurtz.SMI
