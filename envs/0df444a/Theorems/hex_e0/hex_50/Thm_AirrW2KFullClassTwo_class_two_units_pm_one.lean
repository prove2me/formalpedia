-- Prove2me | Theorems.hex_e0.hex_50.Thm_AirrW2KFullClassTwo_class_two_units_pm_one
-- name    : AirrW2KFullClassTwo.class_two_units_pm_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:36.539589+00:00
-- url     : https://prove2.me/theorems/e05030db-5883-5fd4-a869-efd7f087f7f0
-- title:
--   Unit Classification $N(u) = 1 \iff u = \pm 1$ in Five Class-Number-Two Rings
-- statement:
--   In $\mathcal{O}_d$ for $d \in \{-15,-20,-24,-40,-52\}$, the only elements of norm $1$ are $\pm 1$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-1ZFQER60GQ96RTAW`](https://airr.science/papers/ARR-2026-1ZFQER60GQ96RTAW/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1ZFQER60GQ96RTAW, https://airr.science/papers/ARR-2026-1ZFQER60GQ96RTAW/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo

open AirrW2KFullClassTwo

theorem AirrW2KFullClassTwo.class_two_units_pm_one {c1 c0 : Int} (hp : IsClassTwoParams c1 c0) (u : QuadInt c1 c0) :
    qNorm u = 1 ↔ u = qOne ∨ u = qNeg qOne := by sorry
