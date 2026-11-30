-- Prove2me | solution 1 for DepthDecay.parent_child
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T05:25:42.348162+00:00
-- url     : https://prove2.me/submissions/6ee504bf-89e5-4e73-bccf-6be8b07fc286

-- Sol generated from Cryptography/DepthDecay/PathRealization.lean
import Mathlib
import Definitions.hex_0b.hex_f7.Def_Cryptography_DepthDecay_PathRealization
import Definitions.hex_d5.hex_f1.Def_Cryptography_DepthDecay_WindowSensor

/-!
# Realizing paths, and an entropy form of the depth decay

The first two files study the descent map `parent` and what a fixed-precision
magnitude probe can read off it.  Here we go the other way: we *build* states
from words, prove that the descent reads the word back letter by letter, and use
that to obtain a counting (pigeonhole) form of the depth decay which is
independent of the explicit straddling construction of
`Cryptography.DepthDecay.NullBeyondInversion`.

## Main results

* `Adm.child`, `letterOf_child`, `parent_child` : the three Berggren children are
  admissibility-preserving sections of the descent, and each child is tagged by
  its own letter.
* `letterAt_build` : the descent path of `build w` is the word `w`.  Every word
  is realized, so the tree really carries `3^k` distinct depth-`k` behaviours.
* `probe_mem_Ico` : on the stratum of states built from `{A,B}`-words the ratio
  stays in `(1,3)`, so a `W`-window probe takes at most `2·2^W` distinct values
  there.
* `probe_collision_of_depth` : **entropy form of the depth decay.**  Once
  `2·2^W < 2^k`, i.e. once the depth exceeds the window budget by two bits, the
  `W`-window sensor must confuse two admissible states whose paths differ at some
  depth below `k`.  The magnitude channel simply does not have the capacity to
  carry the deep letters.
-/

open DepthDecay









/-! ### The bounded-ratio stratum -/







/-! ### Entropy form of the depth decay -/



open DepthDecay in
theorem solution{s : ℕ × ℕ} (h : Adm s) (x : Letter) :
    parent (DepthDecay.child x s) = s := by
  obtain ⟨hp, hlt, _, _⟩ := h
  cases x with
  | A =>
    have h1 : 2 * s.1 - s.2 < 2 * s.1 := by omega
    have harith : 2 * s.1 - (2 * s.1 - s.2) = s.2 := by omega
    simp only [parent, DepthDecay.child, h1, if_true, harith]
  | B =>
    have h1 : ¬ (2 * s.1 + s.2 < 2 * s.1) := by omega
    have h2 : 2 * s.1 + s.2 < 3 * s.1 := by omega
    have harith : 2 * s.1 + s.2 - 2 * s.1 = s.2 := by omega
    simp only [parent, DepthDecay.child, h1, h2, if_true, if_false, harith]
  | C =>
    have h1 : ¬ (s.1 + 2 * s.2 < 2 * s.2) := by omega
    have h2 : ¬ (s.1 + 2 * s.2 < 3 * s.2) := by omega
    have harith : s.1 + 2 * s.2 - 2 * s.2 = s.1 := by omega
    simp only [parent, DepthDecay.child, h1, h2, if_false, harith]
