-- Prove2me | Theorems.hex_df.hex_a2.Thm_MFIrrev_Equilibrium_ratio_moment_bound
-- name    : MFIrrev.Equilibrium.ratio_moment_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:00:23.365264+00:00
-- url     : https://prove2.me/theorems/dfa2bdd2-f3fb-5811-a2f3-bd84cf3d8f57
-- title:
--   $E[V|Y_{s+h}/Y_s-1|^k(Y_{s+h}/Y_s)^j]\le C h^{k/2}E[V]$
-- statement:
--   Work in the setting of Section 2. Let $Y$ be the uncontrolled capacity started at $1$,
--
--   $$Y_t=\exp\Big(-\delta t-\tfrac12\int_0^t\sigma^2_{\varepsilon_u}\,du+\int_0^t\sigma_{\varepsilon_u}\,dB_u\Big),\qquad t\ge0,$$
--
--   and for $s\ge0$, $h>0$ let $R_{s,h}=Y_{s+h}/Y_s$. For all integers $k,j\ge0$ there is a constant $C=C(k,j)$, depending only on the model parameters, such that for all $s\ge0$, all $h\in(0,1]$ and every nonnegative, integrable, $\mathcal F_s$-measurable random variable $V$,
--
--   $$E\Big[V\,|R_{s,h}-1|^k\,R_{s,h}^{\,j}\Big]\le C\,h^{k/2}\,E[V],$$
--
--   and the random variable inside the expectation is integrable.
--
--   These conditional moment bounds say that the relative increment of the capacity over a time step $h$ is of order $\sqrt h$ in every $L^p$. They control the remainder terms of the second-order Taylor expansion when Itô's formula for $e^{-\rho t}w(X_t,\varepsilon_t)$ is used in the verification argument of Proposition 4.1.
--
--   **Formalization Note** $Y$ is `Y m S 1`; the hypothesis on $V$ is `Measurable[S.ℱ s] V`. The bound $h^{k/2}$ is written `Real.sqrt h ^ k`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 2, eq. (2.4) (capacity dynamics) and Appendix A, proof of Proposition 4.1, verification theorem, application of Itô–Meyer's formula to e^{-ρt}w(X_t, ε_t) leading to (A.9), pp. 26–27

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ratio_moment_bound (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 →
      ∀ V : Ω → ℝ, Measurable[S.ℱ s] V → (∀ ω, 0 ≤ V ω) → Integrable V P →
      Integrable (fun ω => V ω * (|Y m S 1 (s + h) ω / Y m S 1 s ω - 1| ^ k *
          (Y m S 1 (s + h) ω / Y m S 1 s ω) ^ j)) P ∧
      ∫ ω, V ω * (|Y m S 1 (s + h) ω / Y m S 1 s ω - 1| ^ k *
          (Y m S 1 (s + h) ω / Y m S 1 s ω) ^ j) ∂P ≤ C * Real.sqrt h ^ k * ∫ ω, V ω ∂P := by sorry
end MFIrrev.Equilibrium
