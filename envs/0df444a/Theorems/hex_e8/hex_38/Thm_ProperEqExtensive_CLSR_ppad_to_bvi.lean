-- Prove2me | Theorems.hex_e8.hex_38.Thm_ProperEqExtensive_CLSR_ppad_to_bvi
-- name    : ProperEqExtensive.CLSR.ppad_to_bvi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:54.96966+00:00
-- url     : https://prove2.me/theorems/e838ff1c-a46c-5c03-932e-97796054c889
-- title:
--   Exact PL fixed points reduce to box-constrained affine variational inequalities
-- statement:
--   Exact fixed points of piecewise linear circuits reduce to box-constrained affine variational inequalities.
--
--   The source problem is the PPAD problem of Definition 2.8. An instance is a piecewise linear arithmetic circuit $f:[0,1]^n\to[0,1]^n$, with gates $+,-,\max,\min$, rational constants and multiplication by constants. A solution is an exact rational fixed point $x=f(x)$. Strings that encode no such circuit have every string as a solution.
--
--   The target problem is the BVI problem (definition `ProperEqExtensive_BVI`). An instance is a rational matrix $M$ and vector $c$, and a solution is a rational $z\in[0,1]^m$ with
--
--   $$
--   z_i>0\Rightarrow (Mz+c)_i\le0,\qquad z_i<1\Rightarrow (Mz+c)_i\ge0\qquad(1\le i\le m).
--   $$
--
--   The theorem states that there is a polynomial-time search reduction from the first problem to the second.
--
--   This is the classical linear-complementarity formulation of piecewise linear fixed points used by Etessami and Yannakakis (2010) to show $\mathrm{Linear\text{-}FIXP}\subseteq\mathsf{PPAD}$. Every gate value becomes a variable in a box large enough that its bounds are never active. A $\max$ gate $z=\max(a,b)$ is written as $z=a+t$ with the complementarity condition $t=\max(0,b-a)$, which is one BVI coordinate. The circuit inputs are constrained by $x_k-f_k(x)$.
--
--   **Formalization Note** Search problems are `TetrisHard.Rows.SearchProblem`. The source problem has every string valid and answer set `ppadProblem c`.
-- source:
--   Etessami and Yannakakis, On the Complexity of Nash Equilibria and Other Fixed Points, SIAM J. Comput. 39(6), 2010, Section 5 (Linear-FIXP = PPAD); arXiv:2602.10096v1 Definition 2.8

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_6c.hex_c1.Def_ProperEqExtensive_BVI

namespace ProperEqExtensive.CLSR

theorem ppad_to_bvi :
    CardinalMatching.SearchReduces
      ⟨fun _ => True, fun c y => y ∈ ProperEqExtensive.ppadProblem c⟩
      ProperEqExtensive.BVI.bviSearch := by
  sorry

end ProperEqExtensive.CLSR
