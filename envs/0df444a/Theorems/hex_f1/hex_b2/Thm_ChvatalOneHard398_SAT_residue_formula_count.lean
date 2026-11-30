-- Prove2me | Theorems.hex_f1.hex_b2.Thm_ChvatalOneHard398_SAT_residue_formula_count
-- name    : ChvatalOneHard398.SAT.residue_formula_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:01:43.975856+00:00
-- url     : https://prove2.me/theorems/f1b2e81f-7e08-573b-9d34-efb1a884d4ed
-- title:
--   Size of the exact-one system of the residue formulation
-- statement:
--   Let $X=X(p,h,H,D,t)$ be the residue formulation, viewed as an exact-one system $X(\mathcal T)$ on $N$ variables. Then
--
--   $$N+\sum_{T\in\mathcal T}|T|\ \le\ 2m\sum_j p_j+66\,C,\qquad C=6m\Big(\sum_jp_j\Big)(\lfloor\log_2\Pi\rfloor+2)+6m'mh(\lfloor\log_2D\rfloor+2).$$
--
--   Indeed, the $m\sum_jp_j$ free variables lie in multiple-choice constraints with $m\sum_jp_j$ literals in total, and each of the at most $C$ functional constraints contributes at most a bounded number of variables, literals and fixings. Together with Lemma 18 this gives the variable bound of Proposition 16(c).
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, proof of Proposition 16(c), p. 26 (each functional constraint adds at most ten variables, six exact-one equations of at most nine literals, and two fixings)

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding

namespace ChvatalOneHard398.SAT

theorem residue_formula_count (a : Params) (ha : a.Valid) :
    (functionalExact (residueSystem a).model).N +
      literalCount (functionalExact (residueSystem a).model) ≤ formulaBound a := by sorry

end ChvatalOneHard398.SAT
