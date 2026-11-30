-- Prove2me | solution 1 for ScanSchemeDecoding.ScanScheme.idx_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T15:01:40.597251+00:00
-- url     : https://prove2.me/submissions/1d53416c-d45d-4e8e-b5ef-4bef646b5d7b

-- Sol generated from Algebra/ScanSchemeDecoding/Core.lean
import Mathlib
import Definitions.hex_56.hex_99.Def_Algebra_ScanSchemeDecoding_Core
import Definitions.hex_5c.hex_52.Def_Algebra_ScanSchemeDecoding_Triangle
import Theorems.hex_1c.hex_52.Thm_ScanSchemeDecoding_ScanScheme_length_scanList
import Theorems.hex_5d.hex_00.Thm_ScanSchemeDecoding_ScanScheme_mem_scanList

/-!
# Scan schemes: honest uniqueness decoding and exact cost accounting

A **scan scheme** on a finite key type `α` with bucket labels in `β` is nothing but a
bucket map `bucket : α → β`.  Decoding a key means scanning its bucket, in the
canonical (linear) order, until the key is found.  Two things are then formalised
here, and both are *exact*, not asymptotic:

* **Honest uniqueness decoding** (`ScanScheme.honest_scanCode`,
  `ScanScheme.decode_eq_some_iff`).  The pair `encode x = (bucket x, idx x)`
  — bucket label together with the *intra-bucket index* — decodes back to `x`, and
  it is the **only** pair that does so.  So `encode` is an injection into
  `β × ℕ` whose decoding is unambiguous: no scheme-level ambiguity is hidden in the
  cost model.
* **Exact cost accounting** (`ScanScheme.decodeCost_eq`).  The total decoding cost
  `∑ x, decodeCost x` equals `∑ b, triangle (fiber b).card` *on the nose*.

The two facts together turn the optimisation of scan schemes into the purely
arithmetic problem solved in `Algebra.ScanSchemeDecoding.Triangle`.
-/

open ScanSchemeDecoding

open Finset


variable {α β : Type*} [Fintype α] [LinearOrder α] [DecidableEq β]

open ScanScheme

variable (S : ScanScheme α β)












lemma self_mem_scanList (x : α) : x ∈ S.scanList (S.bucket x) := by simp









open ScanScheme

variable (S : ScanScheme α β)






open ScanSchemeDecoding in
theorem solution(x : α) : S.idx x < (S.fiber (S.bucket x)).card := by
  classical
  have := List.idxOf_lt_length_iff.mpr (self_mem_scanList S x)
  simpa [idx] using this
