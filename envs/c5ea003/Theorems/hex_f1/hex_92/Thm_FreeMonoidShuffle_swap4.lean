-- Prove2me | Theorems.hex_f1.hex_92.Thm_FreeMonoidShuffle_swap4
-- name    : FreeMonoidShuffle.swap4
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:50:17.364915+00:00
-- url     : https://prove2.me/theorems/f192a9f7-9964-4b48-b5b7-930996b5845f
-- title:
--   Transposition of a four-fold counting sum.
-- statement:
--   Transposition of a four-fold counting sum.
--
--   ```lean
--   theorem FreeMonoidShuffle.swap4(P : Multiset A) (Q : Multiset B) (R : Multiset C) (S : Multiset D)
--       (T : A → B → C → D → ℕ) :
--       (P.map (fun p => (Q.map (fun q =>
--           (R.map (fun r => (S.map (fun s => T p q r s)).sum)).sum)).sum)).sum
--         = (R.map (fun r => (S.map (fun s =>
--           (P.map (fun p => (Q.map (fun q => T p q r s)).sum)).sum)).sum)).sum := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/DeconcatenationShuffle.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/DeconcatenationShuffle.lean#L57

-- Thm stub generated from Novelty/DeconcatenationShuffle.lean
import Mathlib
import Definitions.hex_19.hex_3b.Def_Novelty_DeconcatenationShuffle
import Definitions.hex_d0.hex_03.Def_Novelty_FreeMonoidUnshuffle
/-
# The deconcatenation coproduct and the shuffle bialgebra

This file completes the picture of `Novelty.FreeMonoidUnshuffle` by treating the *other*
of the two mutually dual bialgebra structures on `K⟨X⟩`:

* `(K⟨X⟩, concatenation, Δ_⧢)` — the graded noncommutative co-commutative bialgebra,
  handled in `Novelty.FreeMonoidUnshuffle` (`unsh_append`, `unsh_coassoc`);
* `(K⟨X⟩, ⧢, Δ_conc)` — the commutative, co-noncommutative bialgebra of this file,
  where `Δ_conc(w) = Σ_{w = z₁z₂} z₁ ⊗ z₂` is the deconcatenation coproduct.

The main theorem `deconc_bind_shuf` is the bialgebra axiom for the second structure:
deconcatenation is an algebra morphism for the shuffle product,

`Δ_conc(u ⧢ v) = Δ_conc(u) ⧢₂ Δ_conc(v)`,

where `⧢₂` is the shuffle product of the tensor square.  The proof is *by duality*: both
sides are computed coefficientwise, the coefficients are transported to the unshuffle
side through `count_shuf_eq_count_unsh`, and there they become the multiplicativity of
the unshuffle coproduct `unsh_append`, up to a purely combinatorial four-fold
transposition of counting sums (`quad_transpose`).
-/

open FreeMonoidShuffle

variable {X : Type*}

/-! ## Elementary counting lemmas -/

variable {A B C D : Type*}

theorem FreeMonoidShuffle.swap4(P : Multiset A) (Q : Multiset B) (R : Multiset C) (S : Multiset D)
    (T : A → B → C → D → ℕ) :
    (P.map (fun p => (Q.map (fun q =>
        (R.map (fun r => (S.map (fun s => T p q r s)).sum)).sum)).sum)).sum
      = (R.map (fun r => (S.map (fun s =>
        (P.map (fun p => (Q.map (fun q => T p q r s)).sum)).sum)).sum)).sum := by sorry
