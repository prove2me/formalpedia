-- Prove2me | Theorems.hex_f4.hex_6b.Thm_BinaryTM2_fold_self_delimiting_fields
-- name    : BinaryTM2.fold_self_delimiting_fields
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:01:00.350286+00:00
-- url     : https://prove2.me/theorems/f46b4149-34df-489a-ab1e-9bae593bf04c
-- title:
--   Polynomial-time folds over concatenated self-delimiting fields
-- statement:
--   Given a polynomial finite bit-stack field reader that preserves any suffix, a polynomial accumulator update, nonempty field encodings, and a polynomial bound on the sizes of all prefix accumulators, there is a polynomial finite bit-stack program computing the fold of a variable-length concatenated list of fields. It requires neither an input length header nor a bound on the numeric magnitude of a field.
-- source:
--   Uniform bit-machine input processing for high-multiplicity Bin Packing, including Lemma 8.

import Mathlib
import Definitions.hex_e2.hex_14.Def_OAILP_QF_BitStackFold
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords

open Function OAI.ExactQuantumFactoring.BitStackProgram

namespace BinaryTM2

theorem fold_self_delimiting_fields {A S : Type} (ea : A → List Bool) (es : S → List Bool) (a₀ : A)
    (hne : ∀ a, 0 < (ea a).length)
    (read : Procedure (fun p : A × List Bool => ea p.1 ++ p.2)
      (prodCode ea (id : List Bool → List Bool)) id)
    (g : S → A → S) (step : Procedure (prodCode es ea) es (fun x => g x.1 x.2))
    (q : Polynomial ℕ)
    (hg : ∀ (xs : List A) (s : S) (i : ℕ),
      (es ((xs.take i).foldl g s)).length ≤ q.eval ((xs.flatMap ea).length + (es s).length)) :
    Nonempty (Procedure (prodCode (fun xs : List A => xs.flatMap ea) es) es
      (fun x : List A × S => x.1.foldl g x.2)) := by sorry

end BinaryTM2
