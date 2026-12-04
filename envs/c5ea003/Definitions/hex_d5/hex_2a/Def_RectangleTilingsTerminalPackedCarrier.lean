-- Prove2me | Definitions.hex_d5.hex_2a.Def_RectangleTilingsTerminalPackedCarrier
-- name    : RectangleTilingsTerminalPackedCarrier
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:09.076906+00:00
-- url     : https://prove2.me/theorems/d52a01ef-ec01-512a-b6b7-e962636c3d51
-- title:
--   RectangleTilingsTerminalPackedCarrier

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Whole macro carriers that may touch either face in each coordinate. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Pad to a fixed macro side count, extending towards the available room.
The opposite edge retains its clearance, including a literal contact. -/
theorem exists_terminalPackedCarrier {d : ℕ} (B F : HalfOpenLatticeBox d)
    (a K mesh : ℕ) (ha : 0 < a) (hnest : F.IsNestedIn B)
    (hF : ∀ j, ∃ n : ℕ, n ≤ K ∧ F.upper j - F.lower j = ((a * n : ℕ) : ℤ))
    (hB : ∀ j, 2 * ((a * K : ℕ) : ℤ) + 2 * (mesh : ℤ) ≤ B.upper j - B.lower j)
    (hlo : ∀ j, F.lower j = B.lower j ∨ (mesh : ℤ) ≤ F.lower j - B.lower j)
    (hhi : ∀ j, F.upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - F.upper j) :
    ∃ C : HalfOpenLatticeBox d, F.IsNestedIn C ∧ C.IsNestedIn B ∧
      (∀ j, C.upper j - C.lower j = ((a * K : ℕ) : ℤ)) ∧
      (∀ j, C.lower j = B.lower j ∨ (mesh : ℤ) ≤ C.lower j - B.lower j) ∧
      (∀ j, C.upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - C.upper j) ∧
      (∀ j, F.lower j - C.lower j ≤ ((a * K : ℕ) : ℤ) ∧
        C.upper j - F.upper j ≤ ((a * K : ℕ) : ℤ)) ∧
      (∀ k : RegularBoxCellIndex C a, ∀ v ∈ (regularBoxCell C a k).finsetCells,
        v ∈ F.finsetCells → (regularBoxCell C a k).finsetCells ⊆ F.finsetCells) ∧
      ∃ lo hi : Fin d → ℕ, (∀ j, lo j ≤ regularBoxWidth C j / a) ∧
        (∀ j, hi j ≤ regularBoxWidth C j / a) ∧
        F = regularBoxEnclosure C a lo hi := by
  choose n hn hWidth using hF
  let size : ℤ := ((a * K : ℕ) : ℤ)
  let toRight (j : Fin d) := F.lower j + size + (mesh : ℤ) ≤ B.upper j
  let o (j : Fin d) : ℕ := if toRight j then 0 else K - n j
  let C : HalfOpenLatticeBox d :=
    ⟨fun j => F.lower j - ((a * o j : ℕ) : ℤ),
     fun j => F.lower j - ((a * o j : ℕ) : ℤ) + size⟩
  have hOffset (j : Fin d) : o j + n j ≤ K := by
    by_cases h : toRight j
    · simpa [o, h] using hn j
    · simp [o, h, Nat.sub_add_cancel (hn j)]
  have hOffsetSize (j : Fin d) :
      ((a * o j : ℕ) : ℤ) + ((a * n j : ℕ) : ℤ) ≤ size := by
    have h := Nat.mul_le_mul_left a (hOffset j)
    rw [Nat.mul_add] at h
    rw [← Nat.cast_add]
    exact Int.ofNat_le.mpr h
  have hCF : F.IsNestedIn C := by
    intro j
    change F.lower j - ((a * o j : ℕ) : ℤ) ≤ F.lower j ∧
      F.lower j ≤ F.upper j ∧ F.upper j ≤ F.lower j - ((a * o j : ℕ) : ℤ) + size
    have h := hOffsetSize j
    have hw := hWidth j
    exact ⟨by omega, (hnest j).2.1, by omega⟩
  have hEnd (j : Fin d) :
      (C.lower j = F.lower j ∧ C.upper j + (mesh : ℤ) ≤ B.upper j) ∨
      (C.upper j = F.upper j ∧ B.lower j + (mesh : ℤ) ≤ C.lower j) := by
    by_cases h : toRight j
    · have hz : o j = 0 := if_pos h
      apply Or.inl
      simpa [C, hz] using h
    · have he : o j + n j = K := by simp [o, h, Nat.sub_add_cancel (hn j)]
      have hh := congrArg (fun x : ℕ => a * x) he
      change a * (o j + n j) = a * K at hh
      rw [Nat.mul_add] at hh
      have hcast : ((a * o j : ℕ) : ℤ) + ((a * n j : ℕ) : ℤ) = size := by
        rw [← Nat.cast_add, hh]
      have hw := hWidth j
      have hb : 2 * size + 2 * (mesh : ℤ) ≤ B.upper j - B.lower j := hB j
      change ¬ F.lower j + size + (mesh : ℤ) ≤ B.upper j at h
      apply Or.inr
      change F.lower j - ((a * o j : ℕ) : ℤ) + size = F.upper j ∧
        B.lower j + (mesh : ℤ) ≤ F.lower j - ((a * o j : ℕ) : ℤ)
      exact ⟨by omega, by omega⟩
  have hCwidth (j : Fin d) : C.upper j - C.lower j = size := by
    change F.lower j - ((a * o j : ℕ) : ℤ) + size - (F.lower j - ((a * o j : ℕ) : ℤ)) = size
    omega
  have hl (j : Fin d) : C.lower j = B.lower j ∨ (mesh : ℤ) ≤ C.lower j - B.lower j := by
    rcases hEnd j with h | h
    · rw [h.1]; exact hlo j
    · exact Or.inr (by have := h.2; omega)
  have hr (j : Fin d) : C.upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - C.upper j := by
    rcases hEnd j with h | h
    · exact Or.inr (by have := h.2; omega)
    · rw [h.1]; exact hhi j
  have hCB : C.IsNestedIn B := by
    intro j
    have hc := hCF j
    exact ⟨(hl j).elim (fun h => h.symm.le) (fun h => by omega),
      hc.1.trans (hc.2.1.trans hc.2.2),
      (hr j).elim Eq.le (fun h => by omega)⟩
  refine ⟨C, hCF, hCB, hCwidth, hl, hr, ?_, ?_⟩
  · intro j
    have h := hCF j
    have hs := hCwidth j
    exact ⟨by omega, by omega⟩
  · have hW (j : Fin d) : regularBoxWidth C j = a * K := by
      simp only [regularBoxWidth, hCwidth, size, Int.toNat_natCast]
    have hQ (j : Fin d) : regularBoxWidth C j / a = K := by
      rw [hW, Nat.mul_div_cancel_left _ ha]
    have hlo' (j : Fin d) : o j ≤ regularBoxWidth C j / a := by
      rw [hQ]; have := hOffset j; omega
    have hhi' (j : Fin d) : o j + n j ≤ regularBoxWidth C j / a := by rw [hQ]; exact hOffset j
    have hcut (j : Fin d) (k : ℕ) (hk : k ≤ K) :
        regularIntervalCut (C.lower j) (regularBoxWidth C j) a k =
          C.lower j + ((a * k : ℕ) : ℤ) := by
      rw [regularIntervalCut, hQ]
      split
      · rw [Nat.mul_comm]
      · have : k = K := by omega
        rw [this, hW]
    have hBox : F = regularBoxEnclosure C a o (fun j => o j + n j) := by
      apply HalfOpenLatticeBox.ext <;> funext j
      · change F.lower j = regularIntervalCut (C.lower j) (regularBoxWidth C j) a (o j)
        rw [hcut j _ (by have := hOffset j; omega)]
        change F.lower j = F.lower j - ((a * o j : ℕ) : ℤ) + _
        omega
      · change F.upper j = regularIntervalCut (C.lower j) (regularBoxWidth C j) a (o j + n j)
        rw [hcut j _ (hOffset j), Nat.mul_add, Nat.cast_add]
        have he := hWidth j
        change F.upper j = F.lower j - ((a * o j : ℕ) : ℤ) + _
        omega
    refine ⟨?_, o, (fun j => o j + n j), hlo', hhi', hBox⟩
    rw [hBox]
    intro k v hv hf
    exact regularBoxCell_meets_enclosure_subset C a ha o (fun j => o j + n j) hlo' hhi' k
      ⟨v, Finset.mem_inter.mpr ⟨hv, hf⟩⟩

end ContinuousRectangleTilings


