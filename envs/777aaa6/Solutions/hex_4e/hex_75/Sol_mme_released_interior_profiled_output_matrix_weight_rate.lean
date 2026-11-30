-- Prove2me | solution 1 for mme_released_interior_profiled_output_matrix_weight_rate
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-23T07:36:50.365876+00:00
-- url     : https://prove2.me/submissions/942b1dd7-bd25-4c48-b801-56ce2e13a043

import Theorems.hex_ec.hex_cb.Thm_mme_released_interior_complete_reference_matrix_weight_rate
import Theorems.hex_e7.hex_03.Thm_mme_intact_reference_restrict_profiled_output
import Theorems.hex_bb.hex_a0.Thm_mme_sixSymmetrization_restrict

open MME MME.RecursiveYZ MME.ReleasedInterior MME.MoreAsymmetryExactSeed MME.CompleteSplit Filter
open MME.RecursiveYZ.Boundary
open scoped BigOperators
universe u

/-- The complete child weight bound holds for the graded, useful output
predicate in any flat coordinate order compatible with the reference address. -/
theorem solution
    (delta : ℝ) (hdelta : 0 < delta) :
    ∀ᶠ k : ℕ in atTop, ∀ (owner : Fin 6) (s : Fin 45),
      (seed owner s).boundary = [] →
      ∃ (nB nI : ℕ) (e : (Fin nB ⊕ Fin nI) ≃ Cell 4 6 (parent s))
        (zB : Fin nB → Fin 3) (zI : Fin nI → Fin 3),
        (∀ j, ((e (.inl j)).2.val (zB j)).val = 0) ∧
        (∀ j i, ((e (.inr j)).2.val i).val = if i = zI j then 2 else 1) ∧
    ∃ B : ∀ r, Boundary.Profile 2
        (splitCount owner s (e (.inl r)).1 (e (.inl r)).2 +
          splitCount owner s (e (.inl r)).1 (complement (parent_total s (e (.inl r)).1) (e (.inl r)).2)),
      (∀ r i w, integerProfile owner s i (e (.inl r)) w = (B r).mu (zB r) i w) ∧
      ∀ (n : Fin 6 → ℕ) (reference : Address 4 6 (parent s) n),
      reference ∈ RecursiveXHash.target (fun r c => (2 * k) * splitCount owner s r c) →
      ∀ (L N : ℕ) (positions : Fin L ≃ Position n)
        (length : L * 2 ^ (2 - 1) = N),
      ∀ (K : Type u) [Field K] (tau : ℝ), 0 ≤ tau →
      ∃ (copies : ℕ) (a b d : Fin copies → ℕ), 0 < copies ∧
        TensorObj.Restrict
          (TensorObj.bigAdd (fun j => MMObj K (a j) (b j) (d j)))
          (sixSymmetrization (ProfiledCW.tensor K (fun i x =>
            Graded (parent_total s) i reference (ProfiledCW.split positions length x) ∧
            Useful (fullCell (parent_total s) reference)
              (fun cell w => (2 * k) * integerProfile owner s i cell w)
              (ProfiledCW.split positions length x)))) ∧
        Real.exp ((∑ r, 6 * tau * (((2 * k : ℕ) : ℝ) *
            (((splitCount owner s (e (.inl r)).1 (e (.inl r)).2 +
                splitCount owner s (e (.inl r)).1 (complement (parent_total s (e (.inl r)).1) (e (.inl r)).2) : ℕ) : ℝ) *
              Real.log 2 * mme_modern_entropyBits
                (fun w ↦ ((B r).count w : ℝ) /
                  ((splitCount owner s (e (.inl r)).1 (e (.inl r)).2 +
                    splitCount owner s (e (.inl r)).1 (complement (parent_total s (e (.inl r)).1) (e (.inl r)).2) : ℕ) : ℝ)) +
              ((∑ w, (B r).count w * ones w : ℕ) : ℝ) * Real.log 5 - delta))) + (∑ t,
      let m := k * ((seed owner s).region.getD (e (.inr t)).1.val 0 *
        (splitWeight owner s (e (.inr t)).1 (e (.inr t)).2 +
          splitWeight owner s (e (.inr t)).1 (complement (parent_total s (e (.inr t)).1) (e (.inr t)).2)) * denominator)
      let N := denominator * m
      let L := (2 * ((((seed owner s).children.find?
        (fun a => a.1 == (e (.inr t)).1.val && a.2.1 == sourceShape owner (e (.inr t)).2)).getD (0, [], 0)).2.2)) * m
      let G := (denominator - 2 * ((((seed owner s).children.find?
        (fun a => a.1 == (e (.inr t)).1.val && a.2.1 == sourceShape owner (e (.inr t)).2)).getD (0, [], 0)).2.2)) * m
      let p : ℝ :=
        (((((seed owner s).children.find?
          (fun a => a.1 == (e (.inr t)).1.val && a.2.1 == sourceShape owner (e (.inr t)).2)).getD
            (0, [], 0)).2.2) : ℝ) / denominator
      ((4 * N : ℕ) : ℝ) *
        (Real.log 2 * (mme_modern_entropyBits ![p, p, 1 - 2 * p] + 2) - delta) +
        ((6 * (4 * G + 2 * L) : ℕ) : ℝ) * tau * Real.log 5 )) ≤
          ∑ j, (((a j * b j * d j : ℕ) : ℝ) ^ tau) := by
  filter_upwards [mme_released_interior_complete_reference_matrix_weight_rate.{u}
    delta hdelta] with k hk
  intro owner s hseed
  obtain ⟨nB, nI, e, zB, zI, hzB, hzI, B, hmu, hweight⟩ := hk owner s hseed
  refine ⟨nB, nI, e, zB, zI, hzB, hzI, B, hmu, ?_⟩
  intro n reference href L N positions length K _ tau htau
  obtain ⟨copies, a, b, d, hcopies, hrestrict, hrate⟩ :=
    hweight n reference href L positions K tau htau
  have hout := mme_intact_reference_restrict_profiled_output (K := K)
    (parent_total s) reference positions length
    (fun i cell w => (2 * k) * integerProfile owner s i cell w)
  exact ⟨copies, a, b, d, hcopies,
    hrestrict.trans (mme_sixSymmetrization_restrict hout), hrate⟩


#print axioms solution
