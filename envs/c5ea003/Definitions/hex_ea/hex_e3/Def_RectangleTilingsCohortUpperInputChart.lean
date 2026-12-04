-- Prove2me | Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
-- name    : RectangleTilingsCohortUpperInputChart
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:34:30.154397+00:00
-- url     : https://prove2.me/theorems/eae35960-4986-57fc-a860-bf5e5f916fda
-- title:
--   RectangleTilingsCohortUpperInputChart

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_41.hex_0d.Def_RectangleTilingsProtectedCohortExterior
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal connected upper input charts for a reflected F or G terminal. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

structure CohortInputBoxChart (g : ℤ) (input : Finset (Site 3))
    (window : HalfOpenLatticeBox 3) where
  count : ℕ
  count_le : count ≤ 2
  box : Fin count → HalfOpenLatticeBox 3
  entrance : Fin count
  fat : ∀ j k, g ≤ (box j).upper k - (box j).lower k
  disjoint : Pairwise (fun j k => Disjoint (box j).finsetCells (box k).finsetCells)
  union_eq : (Finset.univ.biUnion fun j => (box j).finsetCells) = input
  attaches : FatRectangularFaceAdjacent g (box entrance) window
  connected : ∀ j, Relation.ReflTransGen (fun j k => FatRectangularFaceAdjacent g (box j) (box k)) entrance j

private theorem orientedFace_of_window {g : ℤ} {a : Site 3} {s : Fin 3 → Bool}
    {i : Fin 3} {lo hi lo' hi' : Site 3} (hCut : hi i = lo' i)
    (v w : Site 3) (h : ∀ j ≠ i,
      lo j ≤ v j ∧ lo' j ≤ v j ∧ w j ≤ hi j ∧ w j ≤ hi' j ∧ g ≤ w j - v j) :
    FatRectangularFaceAdjacent g (openCornerBox a s lo hi) (openCornerBox a s lo' hi') := by
  refine ⟨i, ?_, ?_⟩
  · cases hs : s i
    · exact Or.inl (by simp [openCornerBox, hs, hCut])
    · exact Or.inr (by simp [openCornerBox, hs, hCut])
  · intro j hj
    obtain ⟨hl, hl', hh, hh', hw⟩ := h j hj
    let B := openCornerBox a s lo hi
    let C := openCornerBox a s lo' hi'
    let T := openCornerBox a s v w
    have hL : max (B.lower j) (C.lower j) ≤ T.lower j := by
      apply max_le
      · cases hs : s j <;> simp [B, T, openCornerBox, hs] <;> omega
      · cases hs : s j <;> simp [C, T, openCornerBox, hs] <;> omega
    have hH : T.upper j ≤ min (B.upper j) (C.upper j) := by
      apply le_min
      · cases hs : s j <;> simp [B, T, openCornerBox, hs] <;> omega
      · cases hs : s j <;> simp [C, T, openCornerBox, hs] <;> omega
    have hW : g ≤ T.upper j - T.lower j := by
      simpa only [T, openCornerBox_width] using hw
    exact hW.trans (sub_le_sub hH hL)

def openCornerFInputChart (a : Site 3) (s : Fin 3 → Bool) (f L q : Fin 3 → ℕ) (T : ℕ)
    (hFat : ∀ j, T ≤ f j) (hFit : ∀ j ≠ 0, q j + 3 * T ≤ f j) :
    CohortInputBoxChart T (openCornerArenas a s f L).footprint.finsetCells
      (openCornerFWindow a s f L (openCornerExitOffset q T) T) := by
  let A := openCornerArenas a s f L
  let W := openCornerFWindow a s f L (openCornerExitOffset q T) T
  have h1 : (q 1 : ℤ) + 3 * (T : ℤ) ≤ f 1 := by exact_mod_cast hFit 1 (by decide)
  have h2 : (q 2 : ℤ) + 3 * (T : ℤ) ≤ f 2 := by exact_mod_cast hFit 2 (by decide)
  refine ⟨1, by decide, fun _ => A.footprint, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j
    change (T : ℤ) ≤ (openCornerRect a s 0 (f 0) 0 (f 1) 0 (f 2)).upper j -
      (openCornerRect a s 0 (f 0) 0 (f 1) 0 (f 2)).lower j
    rw [openCornerRect_width]
    have ht : (T : ℤ) ≤ f j := by exact_mod_cast hFat j
    fin_cases j <;> exact ht
  · intro j k h
    exact (h (Subsingleton.elim j k)).elim
  · simp [A]
  · change FatRectangularFaceAdjacent T A.footprint W
    refine orientedFace_of_window (i := 0) ?_
      (![0, (openCornerExitOffset q T 1 : ℤ), (openCornerExitOffset q T 2 : ℤ)] : Site 3)
      (![0, (openCornerExitOffset q T 1 : ℤ) + T, (openCornerExitOffset q T 2 : ℤ) + T] : Site 3) ?_
    · rfl
    · intro j hj
      fin_cases j <;> simp_all [openCornerExitOffset] <;> omega
  · intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    exact .refl

def openCornerGInputChart (a : Site 3) (s : Fin 3 → Bool) (f L q : Fin 3 → ℕ) (T : ℕ)
    (hL : ∀ j, f j ≤ L j) (hFat : ∀ j, T ≤ f j)
    (hY : f 1 + T ≤ L 1) (hZ : f 2 + T ≤ L 2) (hFit : ∀ j ≠ 1, q j + 3 * T ≤ f j) :
    CohortInputBoxChart T (openCornerArenas a s f L).gTerminal
      (openCornerGWindow a s f L (openCornerExitOffset q T) T) := by
  let A := openCornerArenas a s f L
  let W := openCornerGWindow a s f L (openCornerExitOffset q T) T
  have hY' : (f 1 : ℤ) + T ≤ L 1 := by exact_mod_cast hY
  have hZ' : (f 2 : ℤ) + T ≤ L 2 := by exact_mod_cast hZ
  have hXf : (T : ℤ) ≤ f 0 := by exact_mod_cast hFat 0
  have hYf : (T : ℤ) ≤ f 1 := by exact_mod_cast hFat 1
  have hZf : (T : ℤ) ≤ f 2 := by exact_mod_cast hFat 2
  have h0 : (q 0 : ℤ) + 3 * (T : ℤ) ≤ f 0 := by exact_mod_cast hFit 0 (by decide)
  have h2 : (q 2 : ℤ) + 3 * (T : ℤ) ≤ f 2 := by exact_mod_cast hFit 2 (by decide)
  refine ⟨2, le_rfl, A.gPiece, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;>
      simp [A, openCornerArenas, openCornerRect_width] <;> omega
  · have h := (openCornerArenas_partitions a s f L hL).gPiece_disjoint
    intro j k hne
    fin_cases j <;> fin_cases k
    · exact (hne rfl).elim
    · exact h
    · exact h.symm
    · exact (hne rfl).elim
  · simp [A, OpenCornerArenas.gTerminal, Finset.univ_fin2]
  · change FatRectangularFaceAdjacent T (A.gPiece 0) W
    refine orientedFace_of_window (i := 1) ?_
      (![(openCornerExitOffset q T 0 : ℤ), 0, (openCornerExitOffset q T 2 : ℤ)] : Site 3)
      (![(openCornerExitOffset q T 0 : ℤ) + T, 0, (openCornerExitOffset q T 2 : ℤ) + T] : Site 3) ?_
    · rfl
    · intro j hj
      fin_cases j <;> simp_all [openCornerExitOffset] <;> omega
  · have h : FatRectangularFaceAdjacent T (A.gPiece 0) (A.gPiece 1) := by
      refine orientedFace_of_window (i := 2) ?_ (![0, (f 1 : ℤ), 0] : Site 3) (![f 0, L 1, 0] : Site 3) ?_
      · rfl
      · intro j hj
        fin_cases j <;> simp_all
        all_goals omega
    intro j
    fin_cases j
    · exact .refl
    · exact .single h

end ContinuousRectangleTilings


