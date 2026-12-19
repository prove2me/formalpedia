-- Prove2me | Theorems.hex_ff.hex_fa.Thm_AirrW2MarkovTypeMax_markov_type_p_maximal_general
-- name    : AirrW2MarkovTypeMax.markov_type_p_maximal_general
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:43:43.283257+00:00
-- url     : https://prove2.me/theorems/fffa4d54-aac5-5f6e-8733-72434c71cc5d
-- title:
--   Maximal Markov Type for All Exponents $1 \le p < \infty$
-- statement:
--   Prove Markov type $p$ implies maximal Markov type $p$ with factor $(88e/3)^{1/p}$ ($1\le p\le 2$) and $\sqrt{88e/3}$ ($p\ge 2$).
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-5M83FN6Y0E9VBRPV`](https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/) (Apache-2.0).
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

theorem AirrW2MarkovTypeMax.markov_type_p_maximal_general (X : Type) [MetricSpace X] (p M : ℝ)
    (hp : 1 ≤ p) (hM : HasMarkovType X p M) :
    HasMaxMarkovType X p
      ((if p ≤ 2 then (88 * Real.exp 1 / 3) ^ (1 / p)
        else Real.sqrt (88 * Real.exp 1 / 3)) * M) := by sorry
