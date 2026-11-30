-- Prove2me | Theorems.hex_ff.hex_3f.Thm_PeskirShiryaev_AmericanPut_stopping_structure
-- name    : PeskirShiryaev.AmericanPut.stopping_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:55.760148+00:00
-- url     : https://prove2.me/theorems/ff3f04eb-a3da-41fe-b928-4d49e5872145
-- title:
--   Structure of the stopping set of the American put
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). Let $b(t)=\sup\{x\in[0,K]:V(t,x)=G(x)\}$ be the boundary. Then
--
--   1. $b$ is nondecreasing on $\mathbb R$ and $b(T)=K$;
--   2. $0\le b(t)<K$ for $0\le t<T$;
--   3. for $0\le t<T$ and $x>0$: $V(t,x)=G(x)$ if and only if $x\le b(t)$;
--   4. $b$ is right-continuous at every $t\in[0,T]$.
--
--   This is the description (25.2.8)-(25.2.9) of the continuation and stopping sets, the monotonicity of paragraph 2(iv) and the right-continuity of paragraph 5(i). Positivity of $b(0)$ (which needs the perpetual put) is not asserted.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, paragraphs 2(ii)-(iv) and 5(i), (25.2.8)-(25.2.9), pp. 380-382

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem stopping_structure {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    Monotone M.boundary ∧ M.boundary M.T = M.K ∧
    (∀ t ∈ Set.Ico 0 M.T, 0 ≤ M.boundary t ∧ M.boundary t < M.K) ∧
    (∀ t ∈ Set.Ico 0 M.T, ∀ x : ℝ, 0 < x →
      (M.value t x = M.payoff x ↔ x ≤ M.boundary t)) ∧
    (∀ t ∈ Set.Icc 0 M.T, ContinuousWithinAt M.boundary (Set.Ici t) t) := by sorry

end PeskirShiryaev.AmericanPut
