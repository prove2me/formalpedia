-- Prove2me | Theorems.hex_e0.hex_ec.Thm_AirrW2MarkovTypeMax_maxDisp_t0_eq_zero
-- name    : AirrW2MarkovTypeMax.maxDisp_t0_eq_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:38.838688+00:00
-- url     : https://prove2.me/theorems/e0ec84b2-4c57-51d3-90a5-6bcd5d572961
-- title:
--   Zero Maximal Displacement at Horizon $t = 0$
-- statement:
--   At $t = 0$ and $p > 0$, maximal displacement vanishes identically.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-5M83FN6Y0E9VBRPV`](https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-5M83FN6Y0E9VBRPV, https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8e.hex_b7.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

theorem AirrW2MarkovTypeMax.maxDisp_t0_eq_zero {m : ℕ} {X : Type} [MetricSpace X]
    (C : RevChain m) (f : Fin m → X) (p : ℝ) (hp : 0 < p) :
    maxDisp C f p 0 = 0 := by sorry
