-- Prove2me | Theorems.hex_f7.hex_63.Thm_EthierKurtz_K2aux_integral_proc_meas
-- name    : EthierKurtz.K2aux.integral_proc_meas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:31:19.510381+00:00
-- url     : https://prove2.me/theorems/f7633d29-fc41-4b2a-9c53-97472b89edcc
-- title:
--   Adaptedness of path integrals of càdlàg processes
-- statement:
--   Let $(\mathcal F_t)$ be a filtration on $\Omega$ and let $X$ be an $(\mathcal F_t)$-adapted process with values in $\mathbb R^d$ and càdlàg paths. Then for every continuous $g:\mathbb R^d\to\mathbb R$ and every $t\ge0$, the path integral
--
--   $$
--   \omega\mapsto\int_0^t g\big(X_v(\omega)\big)\,dv
--   $$
--
--   is $\mathcal F_t$-measurable.
--
--   This makes the compensator-type processes $\int_0^t b(X_v)\,dv$ and $\int_0^t a(X_v)\,dv$ adapted. Their discrepancies from $B$ and $A$ can then be used to define stopping times.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 7, Theorem 4.1 (proof of the localized generator identity, pp. 354-356)

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

theorem integral_proc_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hXpath : HasCadlagPaths X)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g) (t : ℝ≥0) :
    Measurable[ℱ t] (fun w => ∫ v in (0 : ℝ)..(t : ℝ), g (X v.toNNReal w)) := by sorry
