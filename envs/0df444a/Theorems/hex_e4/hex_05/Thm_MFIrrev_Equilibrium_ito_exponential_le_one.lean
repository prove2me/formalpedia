-- Prove2me | Theorems.hex_e4.hex_05.Thm_MFIrrev_Equilibrium_ito_exponential_le_one
-- name    : MFIrrev.Equilibrium.ito_exponential_le_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:28:52.147373+00:00
-- url     : https://prove2.me/theorems/e4055275-4205-5a8b-af1e-18980bb94f0e
-- title:
--   The stochastic exponential $e^{M_t-\frac12\langle M\rangle_t}$ has expectation at most $1$
-- statement:
--   Let $(\Omega,\mathcal F,\mathbb F,P)$ carry the Brownian motion $B$ and the independent two-state regime chain $\varepsilon$ of Section 2, and let
--   $$M_t=\int_0^t\sigma_{\varepsilon_s}\,dB_s ,\qquad \langle M\rangle_t=\int_0^t\sigma^2_{\varepsilon_s}\,ds .$$
--   Then for every time $t\ge0$ and every initial regime $i\in\{1,2\}$ the stochastic exponential has expectation at most one under the conditional law $P_{(\cdot,i)}=P(\,\cdot\mid\varepsilon_0=i)$:
--   $$\mathbb E_{(\cdot,i)}\Big[\exp\Big(M_t-\tfrac12\langle M\rangle_t\Big)\Big]\le 1 .$$
--
--   This is the (super)martingale property of the exponential $\big(e^{\pm\int_0^s\sigma_{\varepsilon_u}dB_u-\frac12\int_0^s\sigma^2_{\varepsilon_u}du}\big)_{s\ge0}$ that the paper uses in its moment estimates (Appendix A, proof of Proposition 4.1, (A.3)–(A.4)). It yields the first-moment bound $\mathbb E_{(x,i)}[\bar X_t]\le x\,e^{(\max_j\sigma_j^2-\delta)t}$ for the process $\bar X$ of (4.14).
--
--   **Formalization Note** The expectation is written as a lower Lebesgue integral of the nonnegative random variable, with respect to `Pcond P S i`. `sigSqInt m S t` is $\langle M\rangle_t$, and `S.M` is the Itô integral given by `IsSetting`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (pp. 25–26), the martingale used for (A.3)–(A.4); setting of Section 2 (2.2)–(2.4)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ito_exponential_le_one (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (i : Fin 2) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (S.M t ω - sigSqInt m S t ω / 2)) ∂(Pcond P S i) ≤ 1 := by
  sorry
end MFIrrev.Equilibrium
