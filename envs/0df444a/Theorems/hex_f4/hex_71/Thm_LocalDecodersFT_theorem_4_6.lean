-- Prove2me | Theorems.hex_f4.hex_71.Thm_LocalDecodersFT_theorem_4_6
-- name    : LocalDecodersFT.theorem_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:52.535485+00:00
-- url     : https://prove2.me/theorems/f471250d-1d8c-5cf0-93dc-19945cac6bf6
-- title:
--   Theorem 4.6 — linear defect erosion for the repetition-code decoder
-- statement:
--   For the repetition-code CA decoder on $\mathbb Z$ with any clock period $q\ge2$, there is a constant $a\ge1$ with the following property. Suppose the initial error configuration is supported in a ball of radius $r\ge1$ centred at $x$ and the initial message configuration is trivial. Then:
--   1. all defects are eliminated by some time $t\le ar$;
--   2. for all $t\ge0$, the correction and syndrome configurations are supported in $B_{ar}(x)$.
--
--   This is Definition 3.3 for the repetition-code decoder.
--
--   Differences from the source: none.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 4.6, p. 31

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Theorem 4.6 (linear defect erosion; arXiv:2609.11457v2, p. 31). For the repetition-code CA
decoder on `ℤ` with any clock period `q ≥ 2` there is `a ≥ 1` such that: if the initial error
configuration is supported in a ball of radius `r ≥ 1` centred at `x` and the initial message
configuration is trivial (default configuration), then (1) all defects are eliminated by some
time `t ≤ a r`, and (2) for all `t ≥ 0` the correction and syndrome configurations are
supported in `B_{a r}(x)`. -/
theorem theorem_4_6 (q : ℕ) (hq : 2 ≤ q) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : ℤ) (E : Finset ℤ),
      (∀ y ∈ E, (|y - x| : ℝ) ≤ r) →
      (∃ t : ℕ, (t : ℝ) ≤ a * r ∧ ∀ y, (repRun q (finIndicator E) t).s y = 0) ∧
      ∀ t : ℕ, ∀ y : ℤ,
        ((repRun q (finIndicator E) t).e y ≠ 0 → (|y - x| : ℝ) ≤ a * r) ∧
        ((repRun q (finIndicator E) t).s y ≠ 0 → (|y - x| : ℝ) ≤ a * r) := by sorry

end LocalDecodersFT
