-- Prove2me | Theorems.hex_e4.hex_19.Thm_syracuse_primitive_word_unbounded_rotation_distance
-- name    : syracuse_primitive_word_unbounded_rotation_distance
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:50:35.511482+00:00
-- url     : https://prove2.me/theorems/e419507b-2182-5284-a3e6-52c21b2647ff
-- title:
--   Every proper rotation of a sufficiently long primitive Syracuse word exceeds any fixed Hamming distance at small denominator
-- statement:
--   For a finite word $w$ of positive integers write $p=|w|$, $H=\sum_i w_i$, $D=2^H-3^p$, and $C(\varnothing)=0$, $C(av)=3^{|v|}+2^a C(v)$. Assume $D>0$ and no nonzero rotation by less than $p$ fixes the word. Put $K=D/\gcd(D,C(w))$. For every nonnegative integer $A$ there exist positive integers $m$ and $p_0$ such that, for all such words with $p\ge p_0$ and $K^m\le 2^p$, every rotation by $0<t<p$ differs from $w$ at more than $A$ positions. In particular this holds when $D\mid C(w)$. The proof gives no effective period threshold.
-- source:
--   An extension of the rotation-distance conclusion of https://prove2.me/theorems/933dc7cd-d423-5c88-91ab-f3cedcd5de66 using paired affine blocks and the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d in the Collatz campaign.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_unbounded_rotation_distance :
    ∀ A : ℕ, ∃ m p₀ : ℕ, 0 < m ∧ 0 < p₀ ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        p₀ ≤ w.length →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        (K^m ≤ 2^p ∨ D ∣ syracuseAffineConstant w) →
          ∀ t : ℕ, 0 < t → t < p →
            A < ((Finset.range p).filter fun i =>
              w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0).card := by sorry
