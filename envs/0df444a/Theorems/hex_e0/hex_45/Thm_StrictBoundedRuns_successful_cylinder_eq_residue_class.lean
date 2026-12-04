-- Prove2me | Theorems.hex_e0.hex_45.Thm_StrictBoundedRuns_successful_cylinder_eq_residue_class
-- name    : StrictBoundedRuns.successful_cylinder_eq_residue_class
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:49.806961+00:00
-- url     : https://prove2.me/theorems/e04594a4-d0c2-5793-94af-584995591577
-- title:
--   The cylinder of $uA$ is one residue class
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** If $uA$ is successful from $r$, then
--
--   $$\{y:\ uA\text{ is successful from }y\}\ =\ \{y:\ y\equiv r \pmod{10\cdot 2^{K(u)+11}}\}.$$
--
--   The native condition is carried by the factor $10$ of the modulus.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem successful_cylinder_eq_residue_class.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem successful_cylinder_eq_residue_class
    {u : List Letter} {r : ℕ}
    (hr : Successful (u ++ [Letter.A]) r) :
    {y : ℕ | Successful (u ++ [Letter.A]) y} =
      {y : ℕ |
        Nat.ModEq (10 * 2 ^ (wordClock u + 11)) y r} := by sorry

end StrictBoundedRuns
