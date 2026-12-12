-- Prove2me | Theorems.hex_f9.hex_cd.Thm_FuzzyExtractors_ImprovedJSFull_multitape_transfer
-- name    : FuzzyExtractors.ImprovedJSFull.multitape_transfer
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T02:24:43.026982+00:00
-- url     : https://prove2.me/theorems/f9cda935-de59-5c7e-a78e-d7b5dd03a937
-- title:
--   Polynomial-time compilation from deterministic binary multitape machines to three local tapes
-- statement:
--   Let $f$ be a function on finite binary strings computed in polynomial time by a deterministic binary multitape Turing machine with finitely many states and a fixed number of work tapes. Both the input and output encodings are the identity.
--
--   There is a deterministic three-tape program and there are integers $C>0$ and $d\ge0$ such that for each input $x$ the program first halts at some step $j$ satisfying
--
--   $$
--   j\le C(|x|+1)^d,\qquad \mathrm{readOutput}(j)=f(x).
--   $$
--
--   The target uses the instruction semantics for the computational clause of Construction 5, with an explicit blank and a separate output tape. This simulation allows polynomial-time bit-string algorithms in the multitape library to be used in that fixed model.
--
--   **Formalization Note** The all-zero coin stream denotes the deterministic run. The source machine may have a clamped input head, arbitrary fixed finite control, two-way work tapes and streaming output.
-- source:
--   Auxiliary simulation for the deterministic program obligation https://prove2.me/theorems/fd62edb8-212c-53d8-9266-f14e72dfadf9, Construction 5, Theorem 6.1 (Dodis et al., https://arxiv.org/pdf/cs/0602007, pp. 21–22). Source model: Complexitylib 0ebd467, MultiTapeTM.ComputableInPolyTime, https://prove2.me/definitions/4c2a91a9-741d-4ab7-aac6-87fb7839444d. The exact compiler statement is an auxiliary lemma for these two specific machine models.

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_50.hex_99.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Deterministic

open FuzzyExtractors.ImprovedJSFull

theorem FuzzyExtractors.ImprovedJSFull.multitape_transfer (f : Bits → Bits)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f (Function.Embedding.refl Bits)
      (Function.Embedding.refl Bits)) :
    ∃ (A : Program) (C d : ℕ), Deterministic A ∧ 0 < C ∧
      ∀ x : Bits, ∃ j, firstHalt A x (fun _ => false) j ∧
        readOutput (run A x (fun _ => false) j) j = f x ∧ j ≤ C*(x.length+1)^d := by sorry
