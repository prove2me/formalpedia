-- Prove2me | solution 1 for ScanSchemeDecoding.ScanScheme.decodeCost_eq
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T15:01:39.004559+00:00
-- url     : https://prove2.me/submissions/67ba1e94-1280-47ac-b9d6-10ba715b305f

-- Sol generated from Algebra/ScanSchemeDecoding/Core.lean
import Mathlib
import Definitions.hex_56.hex_99.Def_Algebra_ScanSchemeDecoding_Core
import Definitions.hex_5c.hex_52.Def_Algebra_ScanSchemeDecoding_Triangle
import Theorems.hex_1c.hex_52.Thm_ScanSchemeDecoding_ScanScheme_length_scanList
import Theorems.hex_ab.hex_8c.Thm_ScanSchemeDecoding_ScanScheme_mem_fiber
import Theorems.hex_aa.hex_85.Thm_ScanSchemeDecoding_ScanScheme_scanList_nodup
import Theorems.hex_ec.hex_12.Thm_ScanSchemeDecoding_sum_succ_idxOf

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











lemma toFinset_scanList (b : β) : (S.scanList b).toFinset = S.fiber b :=
  Finset.sort_toFinset _ _










open ScanScheme

variable (S : ScanScheme α β)

/-- The exact cost of one bucket: scanning every key of a bucket of size `k` costs
`triangle k`. -/
theorem bucket_cost_eq (b : β) :
    ∑ x ∈ S.fiber b, S.decodeCost x = triangle (S.fiber b).card := by
  classical
  have hrw : ∀ x ∈ S.fiber b, S.decodeCost x = (S.scanList b).idxOf x + 1 := by
    intro x hx
    have : S.bucket x = b := by simpa using hx
    simp [decodeCost, idx, this]
  rw [Finset.sum_congr rfl hrw, ← toFinset_scanList S b,
    sum_succ_idxOf _ (scanList_nodup S b)]
  simp [toFinset_scanList S b]





open ScanSchemeDecoding in
theorem solution[Fintype β] :
    ∑ x, S.decodeCost x = ∑ b, triangle (S.fiber b).card := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ S.bucket S.decodeCost]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have : {x ∈ (Finset.univ : Finset α) | S.bucket x = b} = S.fiber b := by
    ext x; simp [fiber]
  rw [this, bucket_cost_eq S b]
