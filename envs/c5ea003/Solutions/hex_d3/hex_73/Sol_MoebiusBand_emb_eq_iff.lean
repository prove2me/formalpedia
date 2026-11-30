-- Prove2me | solution 1 for MoebiusBand.emb_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T22:22:37.551667+00:00
-- url     : https://prove2.me/submissions/e2d2fbc6-1d26-44a2-8845-6deda25301b7

-- Sol generated from MachineLearning/MoebiusBandArithmetic.lean
import Mathlib
import Definitions.hex_46.hex_99.Def_MachineLearning_MoebiusBandArithmetic

/-!
# Arithmetic on the Möbius band: testing the "Möbius integers" conjecture

The Möbius band is modelled as `M = ([0,1] × ℝ)/((0,y) ∼ (1,−y))`, realised here as
the quotient of `ℝ × ℝ` by the relation `MoebRel` that identifies `(0,y)` with
`(1,−y)` (points outside the seam are identified with nothing but themselves).

The proposed "Möbius integers" are the images of

  `emb n = (1/2 + 1/(2n), |n|)`.

We test every claim of the conjecture. The outcome is a mixture of one confirmation
and four refutations:

* **Confirmed.** The value map `val (x,y) = y(2x−1)` *is* well defined on `M`
  (`val_respects`, `valM`), and the seam point is genuinely twisted:
  `⟦(0,−1)⟧ = ⟦(1,1)⟧` (`twist_point`).
* **Refuted (no induced ring).** Neither coordinatewise addition nor coordinatewise
  multiplication descends to `M`: `no_induced_add`, `no_induced_mul`. Hence
  "`Z_M` is a ring under the induced operations from `ℝ × ℝ/∼`" is false at the
  level of the operations themselves.
* **Refuted (the value map collapses ℤ).** `val (emb n) = sign n`
  (`val_emb`), so the embedding does *not* represent `n`; it only records its sign,
  and e.g. `2` and `3` receive the same value (`val_collapse`).
* **Refuted (1 and −1 are not identified).** `⟦emb 1⟧ ≠ ⟦emb (−1)⟧`
  (`emb_one_ne_emb_neg_one`); in fact `emb` is injective into `M`
  (`emb_injective`), so `Z_M ≃ ℤ` as a set — no one-point compactification.
  Moreover `Z_M` is unbounded, hence not compact (`emb_range_not_compact`).
* **Refuted (the proposed zero divisors).** The alleged nonzero factor `(1,0)` is
  *equal to zero* in `M` (`one_zero_eq_zero`) and is not a Möbius integer at all
  (`one_zero_not_moebius_integer`).

The positive algebraic content that survives is developed in
`MachineLearning.MoebiusTwistRing`, where the twist is a unit of order two in
`ℤ[t]/(t²−1)`, a genuine commutative ring that is not a domain.
-/

open MoebiusBand









/-! ### Confirmed: the value map descends -/






/-! ### Refuted: no induced ring operations -/



/-! ### The proposed embedding of ℤ -/











/-! ### Refuted: the proposed zero divisors -/





open MoebiusBand in
theorem solution{m n : ℤ} : emb m = emb n ↔ m = n := by
  constructor
  · intro h
    have h2 : |(m : ℝ)| = |(n : ℝ)| := congrArg Prod.snd h
    have h1 : 1 / 2 + 1 / (2 * (m : ℝ)) = 1 / 2 + 1 / (2 * (n : ℝ)) := congrArg Prod.fst h
    have hinv : 1 / (2 * (m : ℝ)) = 1 / (2 * (n : ℝ)) := by linarith
    have habs : m.natAbs = n.natAbs := by
      have hm' : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [Nat.cast_natAbs]
        push_cast
        ring
      have hn' : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
        rw [Nat.cast_natAbs]
        push_cast
        ring
      have : ((m.natAbs : ℕ) : ℝ) = ((n.natAbs : ℕ) : ℝ) := by rw [hm', hn', h2]
      exact_mod_cast this
    rcases eq_or_ne m 0 with rfl | hm
    · omega
    · have hn : n ≠ 0 := by omega
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have : (m : ℝ) = (n : ℝ) := by
        field_simp at hinv
        linarith
      exact_mod_cast this
  · rintro rfl; rfl
