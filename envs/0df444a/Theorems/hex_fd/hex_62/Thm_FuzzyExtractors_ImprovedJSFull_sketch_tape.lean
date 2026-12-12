-- Prove2me | Theorems.hex_fd.hex_62.Thm_FuzzyExtractors_ImprovedJSFull_sketch_tape
-- name    : FuzzyExtractors.ImprovedJSFull.sketch_tape
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T02:13:50.578767+00:00
-- url     : https://prove2.me/theorems/fd62edb8-212c-53d8-9266-f14e72dfadf9
-- title:
--   Construction 5 — uniform deterministic tape program for the high coefficients
-- statement:
--   Let $F$ be a finite field with $n$ elements given by any polynomial-basis presentation. Fix $0\le t\le s\le n$, and let the input list enumerate an $s$-element set $w$ without repetition. Write $\prod_{x\in w}(z-x)=\sum_{i=0}^s a_i z^i$.
--
--   There exist a single deterministic three-tape binary program, a constant $C>0$ and an exponent $d\in\mathbb N$ such that, for every such input with the field descriptor and parameters, the program first halts at some step $j$ with
--
--   $$
--   \mathrm{output}=\mathrm{encode}_F(a_{s-1},\ldots,a_{s-t}),\qquad
--   j\le C(1+s+t+\lceil\log_2 n\rceil)^d .
--   $$
--
--   This is the sketch-generation part of the running-time assertion of Theorem 6.1. It includes the empty vector for $t=0$.
--
--   **Formalization Note** The all-zero coin stream specifies the unique run of a program with no random instructions.
-- source:
--   Dodis, Ostrovsky, Reyzin, Smith, https://arxiv.org/pdf/cs/0602007, Construction 5 (printed p. 21), Theorem 6.1 (p. 22), computational clause as specified by https://prove2.me/theorems/030c1ab8-bcd1-41dd-8ed9-53513f28f5bc

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS

theorem FuzzyExtractors.ImprovedJSFull.sketch_tape :
    ∃ (A : Program) (C : ℝ) (d : ℕ), Deterministic A ∧ 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P : Presentation F)
        (s t : ℕ), t ≤ s → s ≤ Fintype.card F →
        ∀ (w : SDifS F s) (xs : List F), Represents xs w →
          ∃ j : ℕ, firstHalt A (P.sketchInput s t xs) (fun _ => false) j ∧
            readOutput (run A (P.sketchInput s t xs) (fun _ => false) j) j =
              P.encodeSketch (sketchCoeffs s t w.val) ∧
            (j : ENNReal) ≤ timeBound C d s t P.universeBits := by sorry
