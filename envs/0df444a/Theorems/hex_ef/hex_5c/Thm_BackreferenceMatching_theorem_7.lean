-- Prove2me | Theorems.hex_ef.hex_5c.Thm_BackreferenceMatching_theorem_7
-- name    : BackreferenceMatching.theorem_7
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:15:45.920426+00:00
-- url     : https://prove2.me/theorems/ef5c6c62-a8df-5704-95ff-7be4fe548f30
-- title:
--   Theorem 7. Near-linear matching with a repeated substring
-- statement:
--   Given four ordinary regular expressions $A,B,C,D$ and a word $w$, decide whether $w=a\,b\,c\,b\,d$ for some $a\in L(A)$, $b\in L(B)$, $c\in L(C)$, and $d\in L(D)$. The two copies of $b$ are identical. One uniform word-RAM algorithm, including preprocessing, runs in $2^{O(s^2)}n\log^2 n$ time for $s=|A|+|B|+|C|+|D|$ and $n=|w|$.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 7 (§§4–12 and Appendix C). https://arxiv.org/html/2605.07289v1#Thmtheorem7

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms

namespace BackreferenceMatching

theorem theorem_7 (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), 0 < c ∧
      ∀ (r : Branch q) (w : Word q),
        DecidesWithin p a q (r.code ++ wordCode w) (ABCBD r w)
          (2 ^ (c * r.size^2) * (w.length + 1) * (logFactor w.length)^2) := by
  sorry

end BackreferenceMatching
