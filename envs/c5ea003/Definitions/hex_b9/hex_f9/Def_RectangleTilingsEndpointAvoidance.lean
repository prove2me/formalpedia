-- Prove2me | Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
-- name    : RectangleTilingsEndpointAvoidance
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:33.471747+00:00
-- url     : https://prove2.me/theorems/b9f9c2e1-5314-5880-ba02-628dfa5dd50f
-- title:
--   RectangleTilingsEndpointAvoidance

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-!
# Finite residue-correct endpoint avoidance

The first candidate is the least point of the desired residue class in
the search interval. Choose the stride to be a multiple of the period
larger than twice the clearance, so each forbidden level excludes at
most one candidate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Search width for at most `K` forbidden levels with closed exclusion
radius `g`, and arbitrary input residue modulo `M`. -/
def endpointAvoidanceWidth (K M g : ℕ) : ℕ := M + K * (2 * g + M)

/-- A residue-correct endpoint outside every closed exclusion
neighborhood occurs in the bounded half-open search interval. -/
theorem exists_residueCorrect_avoiding_endpoints
    (levels : Finset ℤ) (K M g : ℕ) (start residue : ℤ)
    (hcard : levels.card ≤ K) (hM : 0 < M) :
    ∃ z : ℤ, start ≤ z ∧ z < start + (endpointAvoidanceWidth K M g : ℤ) ∧
      Int.ModEq (M : ℤ) z residue ∧ ∀ a ∈ levels, (g : ℤ) < |z - a| := by
  classical
  let first := residue + roundUpMultiple M (start - residue)
  let stride := roundUpMultiple M (2 * (g : ℤ) + 1)
  let candidate (i : Fin (K + 1)) := first + ((i.val : ℤ) * stride)
  obtain ⟨hfirstDvd, hfirstLo, hfirstHi⟩ := roundUpMultiple_spec hM (start - residue)
  obtain ⟨hstrideDvd, hstrideLo, hstrideHi⟩ := roundUpMultiple_spec hM (2 * (g : ℤ) + 1)
  have hstride : 2 * (g : ℤ) < stride ∧ stride ≤ 2 * (g : ℤ) + M := by
    change 2 * (g : ℤ) + 1 ≤ stride at hstrideLo
    change stride < (2 * (g : ℤ) + 1) + M at hstrideHi
    constructor <;> omega
  have hstride0 : 0 ≤ stride := by
    have h := hstride.1
    omega
  have hsep (i j : Fin (K + 1)) (hij : i.val < j.val) :
      candidate i + 2 * (g : ℤ) < candidate j := by
    have h := mul_le_mul_of_nonneg_right
      (show (i.val : ℤ) + 1 ≤ (j.val : ℤ) by omega) hstride0
    rw [add_mul, one_mul] at h
    have hs := hstride.1
    change first + (i.val : ℤ) * stride + 2 * (g : ℤ) < first + (j.val : ℤ) * stride
    omega
  have hvalid : ∃ i : Fin (K + 1), ∀ a ∈ levels, (g : ℤ) < |candidate i - a| := by
    by_contra! h
    choose excluded hmem hgap using h
    have hinj : Function.Injective excluded := by
      intro i j he
      have hi := abs_le.mp (hgap i)
      have hj := abs_le.mp (hgap j)
      rw [← he] at hj
      rcases lt_trichotomy i.val j.val with hij | hij | hji
      · have hd := hsep i j hij
        omega
      · exact Fin.ext hij
      · have hd := hsep j i hji
        omega
    have hc := Finset.card_le_card_of_injOn excluded
      (s := (Finset.univ : Finset (Fin (K + 1)))) (t := levels) (fun i _ => hmem i) hinj.injOn
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨i, hAvoid⟩ := hvalid
  refine ⟨candidate i, ?_, ?_, ?_, hAvoid⟩
  · have hi : 0 ≤ (i.val : ℤ) * stride := mul_nonneg (Int.natCast_nonneg _) hstride0
    change start ≤ first + (i.val : ℤ) * stride
    dsimp only [first]
    omega
  · have hi : i.val ≤ K := Nat.lt_succ_iff.mp i.isLt
    have hmul : (i.val : ℤ) * stride ≤ (K : ℤ) * (2 * (g : ℤ) + M) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hstride0).trans
        (mul_le_mul_of_nonneg_left hstride.2 (Int.natCast_nonneg _))
    change first + (i.val : ℤ) * stride < start + (endpointAvoidanceWidth K M g : ℤ)
    dsimp only [first, endpointAvoidanceWidth]
    push_cast
    omega
  · have hstep : (M : ℤ) ∣ (i.val : ℤ) * stride := dvd_mul_of_dvd_right hstrideDvd _
    have h := (Int.ModEq.refl residue).add (Int.modEq_zero_iff_dvd.mpr (dvd_add hfirstDvd hstep))
    simpa only [candidate, first, add_assoc, add_zero] using h

















end ContinuousRectangleTilings


