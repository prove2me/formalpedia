-- Prove2me | Theorems.hex_f0.hex_b9.Thm_EthierKurtz_localized_martingale_modulus
-- name    : EthierKurtz.localized_martingale_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:27:03.201962+00:00
-- url     : https://prove2.me/theorems/f0b94c17-d6bb-4904-af23-bd606e06d394
-- title:
--   Localized modulus bound for a stopped local martingale with controlled compensator
-- statement:
--   This is a quantitative, single-probability-space form of the localized modulus estimate in the proof of Ethier–Kurtz, Theorem 7.4.1. It controls the oscillations of a stopped local martingale whose quadratic compensator stays close to an increasing process of bounded slope.
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Let $U,V,Q$ be real adapted càdlàg processes, and let $I$ be a real adapted process with continuous paths and $I_0=0$. Put $M=U-V$, and assume that both $M$ and $M^2-Q$ are local martingales, in the sense of Ethier–Kurtz, Chapter 2, Section 3. Let $\tau$ be a stopping time and $T\ge0$, $c\ge0$. Assume that, for all $s\le t$ with $t\le\tau$,
--
--   $$
--   0\le I_t-I_s\le c\,(t-s).
--   $$
--
--   For a process $Y$ and $p\ge1$, write
--
--   $$
--   J_p(Y)=E\Big[\sup_{0<t\le T\wedge\tau}|Y_t-Y_{t-}|^p\Big]
--   $$
--
--   for the expected largest jump up to $T\wedge\tau$. Assume $J_2(U)$, $J_2(V)$ and $J_1(Q)$ are finite. Then for all $\gamma>0$, $\delta>0$, integers $K\ge1$ and $\varepsilon>0$,
--
--   $$
--   \begin{aligned}
--   P\Big(\exists\,s,t\le T,\ |s-t|\le\delta:\ |M_{s\wedge\tau}-M_{t\wedge\tau}|\ge5\varepsilon\Big)
--   \le\;& P\Big(\exists\,t\le T\wedge\tau:\ |Q_t-I_t|\ge\tfrac{\gamma}{2}\Big)+\frac{4}{\varepsilon^2}\big(J_2(U)+J_2(V)\big)\\
--   &+\frac{c(T+2)+2\gamma+J_1(Q)}{K\varepsilon^2}+\frac{K\big(2c\delta+2\gamma+J_1(Q)\big)}{\varepsilon^2}.
--   \end{aligned}
--   $$
--
--   In the diffusion-approximation setting, $M=X_n-B_n$, $Q=A_n$ and $I_t=\int_0^t a(X_n(s))\,ds$, with $\tau$ the exit time of $X_n$ from a ball. The right-hand side then becomes small by choosing $K$ large, then $\delta$ and $\gamma$ small, and finally $n$ large, which yields C-tightness of the stopped processes.
--
--   **Formalization Note** Local martingales are given by `IsSourceLocalMartingale`, and the expected largest jump is the platform definition `expectedStoppedMaxJump`. Probabilities are taken with `P.real`, and the events need not be measurable.
-- source:
--   Ethier, Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 7, Section 4, proof of Theorem 7.4.1 (relative compactness of the stopped processes, using the stopping times and estimates of the proof)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- Quantitative modulus bound for a stopped local martingale `M = U - V` whose
quadratic compensator `Q` stays close to an increasing process `I` of bounded slope. -/
theorem localized_martingale_modulus {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (U V Q I : ℝ≥0 → Ω → ℝ)
    (hU : ∀ t, Measurable[ℱ t] (U t)) (hV : ∀ t, Measurable[ℱ t] (V t))
    (hQ : ∀ t, Measurable[ℱ t] (Q t)) (hI : ∀ t, Measurable[ℱ t] (I t))
    (hUpath : HasCadlagPaths U) (hVpath : HasCadlagPaths V) (hQpath : HasCadlagPaths Q)
    (hIcont : ∀ ω, Continuous (fun t => I t ω))
    (hM : IsSourceLocalMartingale P ℱ (fun t ω => U t ω - V t ω))
    (hMM : IsSourceLocalMartingale P ℱ (fun t ω => (U t ω - V t ω) ^ 2 - Q t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
    (hI0 : ∀ ω, I 0 ω = 0)
    (hIinc : ∀ ω (s t : ℝ≥0), s ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      0 ≤ I t ω - I s ω ∧ I t ω - I s ω ≤ c * ((t : ℝ) - s))
    (hJU : expectedStoppedMaxJump P U 2 T τ ≠ ∞) (hJV : expectedStoppedMaxJump P V 2 T τ ≠ ∞)
    (hJQ : expectedStoppedMaxJump P Q 1 T τ ≠ ∞)
    (γ : ℝ) (hγ : 0 < γ) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
      5 * ε ≤ |stoppedProcess (fun t ω => U t ω - V t ω) τ s ω -
        stoppedProcess (fun t ω => U t ω - V t ω) τ t ω|} ≤
      P.real {ω | ∃ t : ℝ≥0, t ≤ T ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ γ / 2 ≤ |Q t ω - I t ω|} +
      4 / ε ^ 2 * ((expectedStoppedMaxJump P U 2 T τ).toReal +
        (expectedStoppedMaxJump P V 2 T τ).toReal) +
      (c * (T + 2) + (2 * γ + (expectedStoppedMaxJump P Q 1 T τ).toReal)) / (K * ε ^ 2) +
      K * (2 * c * δ + (2 * γ + (expectedStoppedMaxJump P Q 1 T τ).toReal)) / ε ^ 2 := by sorry
end EthierKurtz
