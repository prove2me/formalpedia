-- Prove2me | Theorems.hex_e9.hex_78.Thm_WangRenyiEntropy_Noninteger_hard_instance_parameters
-- name    : WangRenyiEntropy.Noninteger.hard_instance_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:09.944683+00:00
-- url     : https://prove2.me/theorems/e9787a92-faab-508b-9fad-9897d727a71c
-- title:
--   Parameter choices of Theorem 3.2 satisfy all numerical requirements
-- statement:
--   The numerical part of the proof of Theorem 3.2.
--
--   Fix a noninteger $\alpha>0$, let $R=(2+4\alpha)e^{|1-\alpha|/2}$, and let $c_0>0$. There are $c>0$, $d_0\ge2$ and $0<\varepsilon_0\le1/16$ such that the following holds for all $d\ge d_0$, $0<\varepsilon\le\varepsilon_0$ (assuming $\frac{d^{1-1/\alpha}}{\varepsilon^2}\le\frac{d}{\varepsilon^{1/\alpha}\log d}$ when $\alpha>1$), all $0\le M\le c\,\frac{d^{\max\{1/\alpha,1\}}}{\varepsilon^{1/\alpha}\log d}$ and all reals $\mu,a_0,a_1$ with $c_0\le\mu\le2$, $c_0\le a_0$, $a_1\le2$, $Ra_0\le a_1$. With $m,s,K,t$ as in the paper ($(m,s)=(d-1,1)$ for $\alpha<1$, $(\lfloor d/2\rfloor,\lfloor d/2\rfloor)$ for $\alpha>1$, $K=\lceil4\log(ed)\rceil$, and $t$ chosen so that $f_1=e^{8|1-\alpha|\varepsilon}f_0$):
--   1. $t>0$, $s\ge1$, $m+s\le d$, $K\ge2$, $1-mt\mu\ge4/5$ and $2eMtK<1$;
--   2. $4(24mt^2+2\sqrt{Mmt^2})+2m(2eMtK)^K\le1/10$;
--   3. $24mt^2+\frac{4(5/4)^{2\alpha}}{\theta_\alpha^2}\big(\frac{mt^{2\alpha}}{s^{2-2\alpha}\varepsilon^2}+\frac{\alpha^24^{\max\{1-\alpha,0\}}mt^2}{\varepsilon^2}\big)\le\frac1{100}$, $\theta_\alpha=\min\{|1-\alpha|,1\}/4$;
--   4. the levels $h_b=\log(mt^\alpha a_b+s^{1-\alpha}(1-mt\mu)^\alpha)/(1-\alpha)$ satisfy $|h_0-h_1|>4\varepsilon$ (in fact $=8\varepsilon$).
--
--   These are the estimates on printed pp. 9-12 showing that the expected sample size $c_{\alpha,R}/(tK)\asymp d^{\max\{1/\alpha,1\}}/(\varepsilon^{1/\alpha}\log d)$ is admissible.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 9-12 (choices of K, R, m, s, t and the closing estimates of Conditions (1)-(2))

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem hard_instance_parameters (α : ℝ) (hα : NonintegerOrder α) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (1 < α → rateB α d ε ≤ rateA α d ε) →
      ∀ M : ℝ, 0 ≤ M → M ≤ c * rateA α d ε →
      ∀ μ a₀ a₁ : ℝ, c₀ ≤ μ → μ ≤ 2 → c₀ ≤ a₀ → a₁ ≤ 2 → hardRatio α * a₀ ≤ a₁ →
        0 < hardT α d ε μ a₀ a₁ ∧ 1 ≤ hardS α d ∧ hardM α d + hardS α d ≤ d ∧ 2 ≤ hardK d ∧
        4 / 5 ≤ 1 - hardM α d * hardT α d ε μ a₀ a₁ * μ ∧
        2 * Real.exp 1 * M * hardT α d ε μ a₀ a₁ * hardK d < 1 ∧
        tvBound (hardM α d) (hardK d) (hardT α d ε μ a₀ a₁) M ≤ 1 / 10 ∧
        concBound α (hardM α d) (hardS α d) (hardT α d ε μ a₀ a₁) ε ≤ 1 / 100 ∧
        4 * ε < |hardLevel α (hardM α d) (hardS α d) (hardT α d ε μ a₀ a₁) μ a₀ -
          hardLevel α (hardM α d) (hardS α d) (hardT α d ε μ a₀ a₁) μ a₁| := by sorry

end WangRenyiEntropy.Noninteger
