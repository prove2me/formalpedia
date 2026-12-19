-- Prove2me | Theorems.hex_f7.hex_83.Thm_P06_ExactFourOptimalPairingResult
-- name    : P06_ExactFourOptimalPairingResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:43:04.807997+00:00
-- url     : https://prove2.me/theorems/f7836daf-f459-579e-87f8-6b512fcfaa44
-- title:
--   Optimal old-stub pairing with positional balanced and indexed dominant witnesses
-- statement:
--   For any finite natural-number deficit profile, designated maximum group index a, and finite indexed subtype of stubs outside a, the premise hMax states every deficit is at most the selected deficit. At P = min(floor(profile.sum/2), profile.sum-profile[a]), a balanced positional antipodal schedule satisfies the first branch of maxDeficitPairingStatement, or the dominant branch supplies an injective pairing from original-index-labelled non-a stubs into distinct local slots of a. Separately, every indexed matching of Q pairs with distinct owners per pair and no endpoint reuse across pairs obeys the same upper bound. Balanced witnesses remain positional and are not converted to IndexedOldStub. This proves the pairing contract only; it is not a complete CNF construction, optimal 4-CNF completion, or IPS theorem.
-- source:
--   P06 exact-four optimal old-stub pairing candidate; repackaged from its standalone Model and Result proof sources.

import Definitions.hex_ea.hex_6a.Def_P06_ExactFourOptimalPairingModel

theorem P06_ExactFourOptimalPairingResult
    (profile : List Nat) (a : Fin profile.length)
    [Fintype {s : IndexedOldStub profile // s.1 ≠ a}]
    (hMax : ∀ n, n ∈ profile → n ≤ profile.get a) :
    maxDeficitPairingStatement profile a
        (min (profile.sum / 2) (profile.sum - profile.get a)) ∧
    (∀ (Q : Nat)
      (pair : Fin Q → IndexedOldStub profile × IndexedOldStub profile),
      (∀ i, (pair i).1.1 ≠ (pair i).2.1) →
      (∀ i j (b c : Bool),
        (if b then (pair i).2 else (pair i).1) =
          (if c then (pair j).2 else (pair j).1) →
        i = j ∧ b = c) →
      Q ≤ min (profile.sum / 2) (profile.sum - profile.get a)) := by sorry
