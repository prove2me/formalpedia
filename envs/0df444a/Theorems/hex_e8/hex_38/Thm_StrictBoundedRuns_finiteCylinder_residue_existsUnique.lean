-- Prove2me | Theorems.hex_e8.hex_38.Thm_StrictBoundedRuns_finiteCylinder_residue_existsUnique
-- name    : StrictBoundedRuns.finiteCylinder_residue_existsUnique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:42.626766+00:00
-- url     : https://prove2.me/theorems/e838bf55-1f21-5b95-8480-ae5d418dff3f
-- title:
--   A finite strict cylinder is exactly one residue class
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   **Theorem.** For every word $w$ over $\{A,B\}$ (with $M(w)=10\cdot2^{K(w)}$, `finiteCylinderModulus`) there is a unique $r<M(w)$ such that for all $x$:
--
--   $$w\text{ is successful from }x\iff x\equiv r\pmod{M(w)}.$$
--
--   In particular every finite strict cylinder is non-empty and is a single residue class modulo $M(w)$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem finiteCylinder_residue_existsUnique.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem finiteCylinder_residue_existsUnique (w : List Letter) :
    ∃! r : ℕ, r < finiteCylinderModulus w ∧
      (∀ x : ℕ, Successful w x ↔
        Nat.ModEq (finiteCylinderModulus w) x r) := by sorry

end StrictBoundedRuns
