-- Prove2me | Theorems.hex_f5.hex_04.Thm_ExpSchoolChoice_footnote_3
-- name    : ExpSchoolChoice.footnote_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:57.609586+00:00
-- url     : https://prove2.me/theorems/f5049b79-1808-59df-a4ed-b08dc7abeba6
-- title:
--   Footnote 3 — rank efficiency implies Pareto efficiency, not conversely
-- statement:
--   (1) In every school choice problem (finite students $I$, finite schools $S$, capacities $q$, strict complete preferences), every rank-efficient matching is Pareto-efficient. (2) There is a school choice problem with a Pareto-efficient matching that is not rank efficient.
--
--   Differences from the source:
--   - encoding: school choice problem (I, S, q, ≻, ⊲) → the problem without priorities; reason: neither rank efficiency nor Pareto efficiency depends on priorities; adding them changes no instance
--   - encoding: some school choice problem → some problem with students Fin n and schools Fin m; reason: every finite problem is isomorphic to one on Fin n, Fin m
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Footnote 3, p. 9

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Footnote 3** (Freer, Klein and Ortega, Experimental School Choice with Parents,
arXiv:2603.24615v1, Footnote 3, p. 9). "Rank efficiency implies Pareto-efficiency, but the
converse need not hold."

(1) In every school choice problem (finite students `I`, finite schools `S`, capacities `q`,
strict complete preferences `P`), every rank-efficient matching is Pareto-efficient.
(2) Some school choice problem has a Pareto-efficient matching that is not rank efficient.

**Formalization Note.** Neither notion depends on priorities, so the problem is given without
them. In (2) the problem is exhibited on students `Fin n` and schools `Fin m` (every finite
problem is isomorphic to one of these). Ranks are the published 0-based ones for Pareto
efficiency and the paper's 1-based ones for total rank; the two orders agree. -/
theorem footnote_3 :
    (∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
        (q : S → ℕ) (P : I → Pref S) (μ : I → S),
        IsMatching q μ → IsRankEfficient q P μ → IsParetoEfficient q P μ) ∧
    (∃ (n m : ℕ) (q : Fin m → ℕ) (P : Fin n → Pref (Fin m)) (μ : Fin n → Fin m),
        IsMatching q μ ∧ IsParetoEfficient q P μ ∧ ¬ IsRankEfficient q P μ) := by sorry

end ExpSchoolChoice
