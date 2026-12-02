-- Prove2me | Theorems.hex_de.hex_ff.Thm_MFIrrev_Equilibrium_capacity_power_dynkin
-- name    : MFIrrev.Equilibrium.capacity_power_dynkin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:55.944834+00:00
-- url     : https://prove2.me/theorems/deffa84d-74af-4bd3-b01b-ae652e8617ef
-- title:
--   Dynkin's formula for powers $Y^q$ of the capacity process
-- statement:
--   Work in the setting of Section 2 (Brownian motion $B$, independent two-state chain $\varepsilon$, filtration $\mathbb F$) and let
--
--   $$Y_t=\exp\Big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_s}ds+\int_0^t\sigma_{\varepsilon_s}dB_s\Big)$$
--
--   be the process $\bar X$ of (4.14) started at $x=1$. For $q,r\in\mathbb R$ and a regime $i$, put
--
--   $$c_q(i)=r+q\delta-\frac{q^2+q}2\,\sigma_i^2 ,$$
--
--   so that $(\bar{\mathcal L}-r)u=-c_q\,u$ for $u(y)=y^q$, where $\bar{\mathcal L}u(y,i)=\tfrac12\sigma_i^2y^2u''-(\delta-\sigma_i^2)yu'+\sum_kP_{ik}u(y,k)$ is the generator (4.15). Then for every bounded $\mathbb F$-stopping time $\tau$ and every initial regime $j$, Dynkin's formula holds:
--
--   $$\bar{\mathbb E}_{(1,j)}\Big[e^{-r\tau}Y_\tau^{\,q}+\int_0^\tau c_q(\varepsilon_s)\,e^{-rs}\,Y_s^{\,q}\,ds\Big]=1 .$$
--
--   Equivalently $\bar{\mathbb E}[e^{-r\tau}u(Y_\tau)]=u(1)+\bar{\mathbb E}\big[\int_0^\tau e^{-rs}(\bar{\mathcal L}-r)u(Y_s)\,ds\big]$ for the power functions $u(y)=y^q$. This is the form of Dynkin's formula used to verify supersolution inequalities for the optimal stopping problem (4.13), for example to show that immediate stopping is optimal for small capacities in Step 3 of the proof of Theorem 4.1.
--
--   **Formalization Note** `Xbar m S 1 t ω` is $Y_t(\omega)$ and `Pcond P S j` is $P(\cdot\mid\varepsilon_0=j)$. The stopping time takes values in $[0,\infty]$ and is bounded by a constant $T$, so `(τ ω).untopD 0` is its (finite) value.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching: process (4.14) and generator (4.15) (p. 15); Dynkin's formula, e.g. Øksendal, Stochastic Differential Equations (6th ed.), Theorem 7.4.1, applied to u(y)=y^q

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem capacity_power_dynkin (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (q r : ℝ) (j : Fin 2) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ)
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    ∫ ω, (Real.exp (-r * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) * Xbar m S 1 ((τ ω).untopD 0) ω ^ q +
      ∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        (r + q * m.δ - (q ^ 2 + q) / 2 * m.σ (S.ε s.toNNReal ω) ^ 2) *
          (Real.exp (-r * s) * Xbar m S 1 s.toNNReal ω ^ q)) ∂(Pcond P S j) = 1 := by sorry
end MFIrrev.Equilibrium
