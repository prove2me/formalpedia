-- Prove2me | Theorems.hex_fc.hex_44.Thm_PolyTimeMBLG_Monotone_Alg_gen_mistakes
-- name    : PolyTimeMBLG.Monotone.Alg.gen_mistakes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:04.180847+00:00
-- url     : https://prove2.me/theorems/fc445d09-3d93-5d52-925e-e5406e6c1ff9
-- title:
--   The generator makes at most $(n+1)p(n)$ mistakes
-- statement:
--   Let $p$ be a real polynomial and $F_n$ the family of languages of monotone $f:\{0,1\}^n\to\{0,1\}$ with at most $p(n)$ maxterms. For every $n\ge1$, every $L\in F_n$ and every enumeration of $L$, the generator of Theorem 11 makes at most
--
--   $$(n+1)\,p(n)$$
--
--   mistakes.
--
--   Mistakes only occur at crucial moments and only on maxterms of $f$, and each word is output at most $n+1$ times at crucial moments.
-- source:
--   Jimenez, Kozachinskiy, Opazo, Polynomial-Time Mistake-Bounded Language Generation, STOC 2027 submission #402, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/402.pdf, Section 5, proof of Theorem 11, pp. 7-8

import Mathlib
import Definitions.hex_3d.hex_87.Def_PolyTimeMBLG_Monotone_Generation
import Definitions.hex_e0.hex_59.Def_PolyTimeMBLG_Monotone_MonotoneFamily
import Definitions.hex_56.hex_f6.Def_PolyTimeMBLG_Monotone_MinCountGenerator

namespace PolyTimeMBLG.Monotone.Alg

theorem gen_mistakes (p : Polynomial ℝ) :
    MakesAtMostMistakes gen (monotoneFamily p) (fun n => ((n : ℝ) + 1) * p.eval (n : ℝ)) := by
  sorry

end PolyTimeMBLG.Monotone.Alg
