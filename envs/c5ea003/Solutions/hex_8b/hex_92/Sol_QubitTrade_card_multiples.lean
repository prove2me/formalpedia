-- Prove2me | solution 1 for QubitTrade.card_multiples
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T16:04:50.809265+00:00
-- url     : https://prove2.me/submissions/9a761516-c49d-47e2-a5d0-a43531004d76

-- Sol generated from Algebra/QubitTrade/RecordCount.lean
import Mathlib
import Definitions.hex_f1.hex_7b.Def_Algebra_QubitTrade_RecordCount
import Definitions.hex_48.hex_28.Def_Algebra_QubitTrade_SampleFungibility

/-!
# QUBIT-TRADE IX: how many samples? `log₂ log₂ r` of them

Above the resolution threshold the only obstruction left is `gcd (k, r) > 1`, and
`SampleFungibility.lean` says a record works exactly when its numerators are
jointly coprime to `r`.  Here we *count* the bad records and get the second half
of the resource ledger:

* `QubitTrade.card_bad_records_le` — the number of length-`m` records of
  numerators that fail the joint-coprimality test is at most
  `ω(r) · r^m / 2^m` (stated multiplicatively, in `ℕ`);
* `QubitTrade.exists_good_record` — hence a *successful* record of length `m`
  exists as soon as `ω(r) < 2^m`;
* `QubitTrade.good_record_of_log_log` — and `m = log₂ log₂ r + 1` samples always
  suffice, since `ω(r) ≤ log₂ r`.

Together with `Threshold.lean`: **`2 log₂ r` qubits and `log₂ log₂ r` samples.**
The register size is forced; the sample count is almost free.  That asymmetry is
the precise sense in which qubits and samples are *not* fungible below the
threshold and only mildly fungible above it.
-/

open QubitTrade

open Finset

variable {r m : ℕ}













open QubitTrade in
theorem solution{p : ℕ} (hp : 0 < p) (hd : p ∣ r) :
    ((Finset.range r).filter (fun x => p ∣ x)).card = r / p := by
  have himg : (Finset.range r).filter (fun x => p ∣ x)
      = (Finset.range (r / p)).image (fun i => p * i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, by rw [Nat.lt_div_iff_mul_lt' hd]; omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ⟨k, rfl⟩⟩
      rw [Nat.lt_div_iff_mul_lt' hd] at hk
      omega
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : p ≠ 0)),
    Finset.card_range]
