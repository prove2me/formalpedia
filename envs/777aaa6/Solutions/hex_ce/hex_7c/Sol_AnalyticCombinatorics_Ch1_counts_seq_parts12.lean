-- Prove2me | solution 1 for AnalyticCombinatorics.Ch1.counts_seq_parts12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-10-24T21:23:35.738264+00:00
-- url     : https://prove2.me/submissions/4a6c99a0-38a2-4a76-a95d-4d0f70b53b24

import Definitions.hex_79.hex_8b.Def_AnalyticCombinatorics_Ch1_OGF_Sequence
import Definitions.hex_7e.hex_3c.Def_AnalyticCombinatorics_Ch1_OGF_SequenceInverse
import Definitions.hex_ce.hex_0f.Def_AnalyticCombinatorics_Ch1_OGF_Fibonacci
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Card

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
/-!
# Ch1 §I.2 / §I.3 — The sequence construction and integer compositions

Flajolet & Sedgewick, Part A, Chapter I. The sequence construction `SEQ(C)` forms
all finite sequences `(γ₁, …, γₘ)` of `C`-objects, with size the sum of the
component sizes. For this to give a (finite) combinatorial class one needs `C` to
have no object of size `0` (F&S's standing side-condition); the positive
component sizes of a size-`n` sequence then form a *composition* of `n`, so we
model `SEQ(C)` over Mathlib's `Composition n`.

This file proves, at the level of counting sequences, the genuine combinatorial
content:

* `counts_seq` — `(SEQ C)ₙ = ∑_{compositions c of n} ∏ᵢ C_{cᵢ}`.
* `counts_seq_posInt` — **integer compositions are sequences of positive
  integers** (F&S §I.3): `(SEQ ℙ)ₙ = #(Composition n) = 2^{n-1}`.

The closed-form generating function of compositions lives in `Compositions.lean`.
-/

namespace AnalyticCombinatorics.Ch1

open PowerSeries Finset

/-- Counting sequence of `SEQ(C)`: `(SEQ C)ₙ = ∑_{compositions c of n} ∏ᵢ C_{cᵢ}`.
The genuine combinatorial content, from `Fintype.card_sigma` and
`Fintype.card_pi`. -/
lemma CombClass.counts_seq (C : CombClass) (n : ℕ) :
    C.seq.counts n
      = ∑ c : Composition n, ∏ i : Fin c.length, C.counts (c.blocksFun i) := by
  change Fintype.card (Σ c : Composition n, ∀ i : Fin c.length, C.Obj (c.blocksFun i)) = _
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.card_pi]
  rfl

end AnalyticCombinatorics.Ch1

/-!
# Ch1 §I.2 — The sequence construction: `SEQ(C)(z) = 1/(1 - C(z))`

Flajolet & Sedgewick, Part A, Chapter I, §I.2, the sequence construction, for a
general class `C` with no object of size `0` (`C.counts 0 = 0`). A sequence
decomposes as `SEQ(C) = ε + C × SEQ(C)` (empty, or first component × rest), so the
counting sequence satisfies a convolution recursion and the OGF satisfies the
functional equation `S(z) = 1 + C(z)·S(z)`, hence

  **`(seq C).ogf · (1 - C.ogf) = 1`**, i.e. `SEQ(C)(z) = 1/(1 - C(z))`.

The combinatorial core is the first-part decomposition of compositions, built from
Mathlib's `Composition.append`/`single`.
-/

namespace AnalyticCombinatorics.Ch1

open PowerSeries Finset

variable {C : CombClass}

lemma consSeq_blocks (n : ℕ) (k : Fin (n + 1)) (c : Composition (n - (k : ℕ))) :
    (consSeq n k c).blocks = ((k : ℕ) + 1) :: c.blocks := by
  simp [consSeq, Composition.single_blocks]

lemma prod_consSeq (n : ℕ) (k : Fin (n + 1)) (c : Composition (n - (k : ℕ))) :
    ((consSeq n k c).blocks.map C.counts).prod
      = C.counts ((k : ℕ) + 1) * (c.blocks.map C.counts).prod := by
  rw [consSeq_blocks, List.map_cons, List.prod_cons]

/-- `counts_seq` rewritten as a sum of products over the blocks list. -/
lemma counts_seq_eq_listProd (m : ℕ) :
    C.seq.counts m = ∑ c : Composition m, (c.blocks.map C.counts).prod := by
  rw [C.counts_seq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Composition.ofFn_blocksFun c, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]

lemma consSeq_bijective (n : ℕ) :
    Function.Bijective
      (fun p : Σ k : Fin (n + 1), Composition (n - (k : ℕ)) => consSeq n p.1 p.2) := by
  constructor
  · rintro ⟨k, cp⟩ ⟨k', cq⟩ hpq
    simp only at hpq
    have hb : ((k : ℕ) + 1) :: cp.blocks = ((k' : ℕ) + 1) :: cq.blocks := by
      rw [← consSeq_blocks, ← consSeq_blocks, hpq]
    rw [List.cons.injEq] at hb
    obtain ⟨hk, hblocks⟩ := hb
    have hkk : k = k' := Fin.ext (by omega)
    subst hkk
    have : cp = cq := Composition.ext hblocks
    subst this
    rfl
  · intro c
    have hne : c.blocks ≠ [] := by rw [Ne, Composition.blocks_eq_nil]; omega
    obtain ⟨b, rest, hbr⟩ := List.exists_cons_of_ne_nil hne
    have hb1 : 1 ≤ b := c.one_le_blocks (by rw [hbr]; exact List.mem_cons_self ..)
    have hsum : b + rest.sum = n + 1 := by
      have hs := c.blocks_sum; rw [hbr, List.sum_cons] at hs; omega
    refine ⟨⟨⟨b - 1, by omega⟩, ⟨rest, ?_, ?_⟩⟩, ?_⟩
    · intro i hi
      exact c.blocks_pos (by rw [hbr]; exact List.mem_cons_of_mem _ hi)
    · change rest.sum = n - (b - 1); omega
    · apply Composition.ext
      rw [consSeq_blocks]
      change (b - 1 + 1) :: rest = c.blocks
      rw [Nat.sub_add_cancel hb1]
      exact hbr.symm

/-- The convolution recursion: a nonempty sequence is a first component (size
`k+1`) followed by a sequence of the remaining size. -/
lemma counts_seq_succ (n : ℕ) :
    C.seq.counts (n + 1)
      = ∑ k : Fin (n + 1), C.counts ((k : ℕ) + 1) * C.seq.counts (n - (k : ℕ)) := by
  rw [counts_seq_eq_listProd,
    ← Fintype.sum_bijective _ (consSeq_bijective n)
        (fun p => ((consSeq n p.1 p.2).blocks.map C.counts).prod)
        (fun c => (c.blocks.map C.counts).prod) (fun _ => rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [prod_consSeq]
  rw [← Finset.mul_sum, ← counts_seq_eq_listProd]

lemma counts_seq_zero : C.seq.counts 0 = 1 := by
  rw [counts_seq_eq_listProd]
  have h : ∀ c : Composition 0, (c.blocks.map C.counts).prod = 1 := by
    intro c
    have hnil : c.blocks = [] := by simp
    simp [hnil]
  simp [h, Finset.card_univ, composition_card]

end AnalyticCombinatorics.Ch1

/-!
# Ch1 §I.3 — Fibonacci numbers as compositions into parts `1` and `2`

Flajolet & Sedgewick, Part A, Chapter I, §I.3. Let `D` be the class with one
object of size `1` and one of size `2`. Then `SEQ(D)` enumerates compositions of
`n` into parts of size `1` and `2`, and

* `counts_seq_parts12` — there are `F_{n+1}` of them (`Nat.fib (n+1)`), via the
  convolution recursion `counts_seq_succ`, which here is the Fibonacci recurrence;
* `ogf_parts12` / `ogf_seq_parts12` — `D(z) = z + z²` and the OGF is
  `1/(1 - z - z²)`, the Fibonacci generating function.
-/

namespace AnalyticCombinatorics.Ch1

open PowerSeries

@[simp] lemma CombClass.counts_parts12 (n : ℕ) :
    CombClass.parts12.counts n = if n = 1 then 1 else if n = 2 then 1 else 0 :=
  Fintype.card_fin _

/-- The Fibonacci recurrence, read off the convolution recursion for `SEQ`. -/
private lemma parts12_rec (n : ℕ) :
    CombClass.parts12.seq.counts (n + 2)
      = CombClass.parts12.seq.counts (n + 1) + CombClass.parts12.seq.counts n := by
  rw [counts_seq_succ, Fin.sum_univ_succ]
  congr 1
  · simp [CombClass.counts_parts12]
  · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [CombClass.counts_parts12]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.eq_of_val_eq h)
      rw [CombClass.counts_parts12, if_neg (by simp only [Fin.val_succ]; omega),
        if_neg (by simp only [Fin.val_succ]; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

end AnalyticCombinatorics.Ch1

open AnalyticCombinatorics AnalyticCombinatorics.Ch1
open PowerSeries
theorem solution (n : ℕ) :
    CombClass.parts12.seq.counts n = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [counts_seq_zero, Nat.fib_one]
  | one =>
    rw [counts_seq_succ, Fin.sum_univ_one]
    simp [CombClass.counts_parts12, counts_seq_zero, Nat.fib_two]
  | more n ih1 ih2 =>
    rw [parts12_rec, ih1, ih2, show n + 2 + 1 = n + 1 + 2 from rfl]
    have h := Nat.fib_add_two (n := n + 1)
    omega
