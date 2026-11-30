-- Prove2me | Theorems.hex_f7.hex_d3.Thm_ChvatalOneHard398_SAT_Dec_dec_correct
-- name    : ChvatalOneHard398.SAT.Dec.dec_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:48.749398+00:00
-- url     : https://prove2.me/theorems/f7d3f352-3679-5791-94f7-943facc0d010
-- title:
--   Theorem 26 — correctness and query bound of the decoding algorithm
-- statement:
--   Let $f$ be a rounding map with the guarantee of Lemma 25: for every BDD instance $x$ of dimension $n\ge1$ with nonsingular basis and every $\nu>\sqrt n$, the output $f(x,\nu)$ is correct (`RoundCorrect`). Suppose that for every valid parameter tuple $a$ of Proposition 16, the satisfying assignments of the formula $F(a)$ are in bijection with the candidate vectors of $a$. Let $q$ be a polynomial that bounds the encoding length of $f(y)$ in terms of the encoding length of $y$.
--
--   Then there is a threshold $N_0$ such that the oracle algorithm $\mathcal A=\texttt{decAlg}\,N_0\,f$ of Theorem 26, run with oracle-call budget $R(x)=\mathrm{rounds}(q)(|\mathrm{enc}(x)|)$, has the following properties:
--
--   1. for every oracle and every input, $\mathcal A$ halts with an output within $R(x)$ rounds;
--   2. $\mathcal A$ solves BDD with promise oracle `ThinQuery`: for every oracle that answers correctly on thin queries and every instance satisfying the BDD promise, the output is the closest lattice vector;
--   3. for every oracle and every input, every query asked within $R(x)$ rounds is a constructed formula $F(a)$ with valid parameters $a$.
--
--   This is the correctness half of Theorem 26. Together with the polynomial running time of the next-step map, it gives the query-decoder statement.
--
--   **Formalization Note.** The bijection hypothesis is part 3 of Proposition 16, and the length bound $q$ comes from the polynomial running time of $f$. Both are stated as hypotheses here.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Theorem 26 and its proof, pp. 30-33

import Mathlib
import Definitions.hex_66.hex_ed.Def_ChvatalOneHard398_SAT_DecAlg

namespace ChvatalOneHard398.SAT.Dec
open ChvatalOneHard398.SAT

theorem dec_correct (f : RoundInput → RoundData)
    (hf_correct : ∀ x, 0 < x.1.n → x.1.basis.det ≠ 0 →
      Real.sqrt x.1.n < (x.2 : ℝ) → RoundCorrect x (f x))
    (hP16 : ∀ a : Params, a.Valid → Nonempty (assignments (latticeFormula a) ≃ candidateVectors a))
    (q : Polynomial ℕ) (hq : ∀ y, (encRoundData (f y)).length ≤ q.eval (encRoundInput y).length) :
    ∃ N0, (∀ orc x, ∃ v, (oracleRun (decAlg N0 f) orc x ((roundsPoly q).eval (encBDD x).length) []).output = some v) ∧
      SolvesBDDWith (decAlg N0 f) (roundsPoly q) ThinQuery ∧
      ∀ orc x, ∀ F ∈ (oracleRun (decAlg N0 f) orc x ((roundsPoly q).eval (encBDD x).length) []).queries,
        ConstructedQuery F := by sorry

end ChvatalOneHard398.SAT.Dec
