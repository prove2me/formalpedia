-- Prove2me | Theorems.hex_ed.hex_ef.Thm_Atlas500_B_fp_field
-- name    : Atlas500.B.fp_field
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:09:37.749773+00:00
-- url     : https://prove2.me/theorems/edef5420-1b0e-5055-99be-d7deaa210d1d
-- title:
--   Every field of a tuple is FP-extractable
-- statement:
--   Every machine in this model receives its input as a `tuple`, so a reduction must be able to take one apart: to call a machine on a field of its own input, or to pass an adversary's challenge along. This statement says it can. For each index `i` there is a polynomial-time function that, given `tuple xs`, returns the `i`-th field.
--
--   Nothing about this is automatic here. `tuple` is self-delimiting — each field carries its length in unary ahead of it — so extracting a field means reading that length and then copying exactly that many bits. But the Atlas output stream is write-only: a machine cannot read, measure, or re-use what it or any other machine has printed. The proof therefore routes every quantity through tapes, where a machine placed on a block of tapes provably cannot disturb the rest.
--
--   Two small machines do the parsing. One prints the leading run of `true`s — the header — and so computes `unary k` where `k` is the first field's length. The other skips the header and its separator and prints the remainder of the input. Two general laws then turn the pair into projections:
--
--   - clipping an output to another output's length gives the first field, `(w.drop (k+1)).take k`;
--   - dropping a prefix measured by another output's length gives the remaining tuple, `(w.drop (k+1)).drop k`.
--
--   Closure under composition turns these two into all of them: the `i`-th field is the head field of the tail applied `i` times.
-- source:
--   Polynomial-time projection of tuple fields, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. Standard sequential-composition construction, cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_field (i : ℕ) : ∃ p : Word → Word, FP p ∧
    ∀ (xs : List Word) (hi : i < xs.length), p (tuple xs) = xs[i] := by
  sorry
