-- Prove2me | Theorems.hex_e8.hex_aa.Thm_EnumeratingComplexity224_Dichotomy_exists_aux_eraser
-- name    : EnumeratingComplexity224.Dichotomy.exists_aux_eraser
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:56:42.375446+00:00
-- url     : https://prove2.me/theorems/e8aa326b-425d-56b8-9ec0-b18216a9fd2f
-- title:
--   A machine that ignores its auxiliary input
-- statement:
--   For every machine $P$ of the effective interpreter model there is a machine $A$ that, given any auxiliary string $y$ and random tape $w$, enumerates exactly what $P$ enumerates with empty program and empty auxiliary input:
--
--   $$A(w,y)=P(w)\qquad\text{for all } y \text{ and } w.$$
--
--   Machine $A$ runs $P$ and answers every read of the auxiliary tape with the end marker. Consequently $R_A(S\mid y)=R_P(S)$, and combined with the optimality of the conditional machine this gives Lemma 12(a): $R(S\mid y)\ge c\,R(S)$.
-- source:
--   Shekhovtsov, Vereshchagin, Zakharov, Enumerating Complexity Revisited, STOC 2027 submission #224, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/224.pdf, Lemma 12(a), p.6

import Definitions.hex_d1.hex_1a.Def_EnumeratingComplexity224_Dichotomy_Machines

namespace EnumeratingComplexity224.Dichotomy

theorem exists_aux_eraser (p : Machine) :
    ∃ a : Machine, ∀ (y : Word) (w : Tape), enumerated a [] y w = enumerated p [] [] w := by sorry

end EnumeratingComplexity224.Dichotomy
