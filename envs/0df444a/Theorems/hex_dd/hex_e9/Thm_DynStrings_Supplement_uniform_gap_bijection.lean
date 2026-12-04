-- Prove2me | Theorems.hex_dd.hex_e9.Thm_DynStrings_Supplement_uniform_gap_bijection
-- name    : DynStrings.Supplement.uniform_gap_bijection
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:43:42.492343+00:00
-- url     : https://prove2.me/theorems/dde99803-65c0-5c02-aef3-36a24f5341b9
-- title:
--   Uniform-gap insertion preserves the uniform order
-- statement:
--   For a finite list of distinct elements and one fresh element, each final permutation is obtained from exactly one pair consisting of an initial permutation and the gap in which the fresh element is inserted. This is the finite sampling step in Lemma 7.4.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=35

import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Prod

theorem DynStrings.Supplement.uniform_gap_bijection :
    ∀ (α : Type) [DecidableEq α] (L : List α) (x : α), L.Nodup → x ∉ L →
      let draws := L.permutations'.toFinset ×ˢ Finset.range (L.length + 1)
      draws.card = (L.length + 1).factorial ∧
      ∀ T : List α, T.Perm (x :: L) →
        (draws.filter (fun y => y.1.insertIdx y.2 x = T)).card = 1 := by sorry
