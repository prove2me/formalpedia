-- Prove2me | solution 1 for ScanSchemeDecoding.ScanScheme.decode_eq_some_iff
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T15:01:41.527854+00:00
-- url     : https://prove2.me/submissions/32025e6b-1bf3-452b-a778-2b846f802b7a

-- Sol generated from Algebra/ScanSchemeDecoding/Core.lean
import Mathlib
import Definitions.hex_56.hex_99.Def_Algebra_ScanSchemeDecoding_Core
import Definitions.hex_5c.hex_52.Def_Algebra_ScanSchemeDecoding_Triangle
import Theorems.hex_5d.hex_00.Thm_ScanSchemeDecoding_ScanScheme_mem_scanList
import Theorems.hex_aa.hex_85.Thm_ScanSchemeDecoding_ScanScheme_scanList_nodup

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

/-- **Honest uniqueness decoding.**  The scan code of a key decodes back to that key. -/
theorem honest_scanCode (x : α) : S.decode (S.encode x) = some x := by
  classical
  exact List.getElem?_idxOf (l := S.scanList (S.bucket x)) (a := x) (self_mem_scanList S x)








open ScanScheme

variable (S : ScanScheme α β)






open ScanSchemeDecoding in
theorem solution{p : β × ℕ} {x : α} : S.decode p = some x ↔ p = S.encode x := by
  classical
  constructor
  · intro h
    obtain ⟨b, i⟩ := p
    simp only [decode] at h
    have hx : x ∈ S.scanList b := List.mem_of_getElem? h
    have hb : S.bucket x = b := by simpa using hx
    have hi : i < (S.scanList b).length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    have hget : (S.scanList b)[i] = x := by
      rw [List.getElem?_eq_getElem hi] at h
      exact Option.some.inj h
    have : (S.scanList b).idxOf x = i := by
      rw [← hget]
      exact List.Nodup.idxOf_getElem (S.scanList_nodup b) i hi
    subst hb
    simp [encode, idx, this]
  · rintro rfl
    exact honest_scanCode S x
