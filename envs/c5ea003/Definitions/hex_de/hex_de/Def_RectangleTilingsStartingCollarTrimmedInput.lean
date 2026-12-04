-- Prove2me | Definitions.hex_de.hex_de.Def_RectangleTilingsStartingCollarTrimmedInput
-- name    : RectangleTilingsStartingCollarTrimmedInput
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:49:21.94155+00:00
-- url     : https://prove2.me/theorems/deded9eb-5ea0-5d2b-9a12-3f6f6007bf79
-- title:
--   RectangleTilingsStartingCollarTrimmedInput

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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_af.hex_dc.Def_RectangleTilingsNativeInputContact
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The two far G slabs still attach to the unchanged native entrance. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

namespace StartingColumnCollar

def bufferedWidths (C : StartingColumnCollar) : Fin 3 → ℕ :=
  ![C.footprintWidth 0, C.footprintWidth 1 + C.collarWidth 0, C.footprintWidth 2 + C.collarWidth 1]

theorem buffered_gTerminal_eq_far (C : StartingColumnCollar)
    (hY : C.footprintWidth 1 + C.collarWidth 0 ≤ C.carrierWidth 1)
    (hZ : C.footprintWidth 2 + C.collarWidth 1 ≤ C.carrierWidth 2) :
    (openCornerArenas C.anchor C.reflected C.bufferedWidths C.carrierWidth).gTerminal =
      (C.far 0).finsetCells ∪ (C.far 1).finsetCells := by
  have hy := Int.ofNat_le.mpr hY
  have hz := Int.ofNat_le.mpr hZ
  ext u
  simp [bufferedWidths, OpenCornerArenas.gTerminal, openCornerArenas, far, mem_openCornerRect, Nat.cast_add]
  omega

end StartingColumnCollar

/-- After deleting the two direct upper sources and the neutral
corner, the remaining terminal chart has at most two cells. It still
meets the actual unchanged lower G aperture through its full window. -/
def FixedApertureBentExit.startingTrimmedGInputChart
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (fat : ℕ) (hT : fat ≤ T) (hF : ∀ j, fat ≤ f j) (hX : f 0 ≤ L 0)
    (hY : f 1 + w 0 + fat ≤ L 1) (hZ : f 2 + w 1 + fat ≤ L 2) :
    let C : StartingColumnCollar := ⟨openCornerAnchor F s, s, f, L, w, u⟩
    CohortInputBoxChart fat ((C.far 0).finsetCells ∪ (C.far 1).finsetCells) X.native.literalArmCore := by
  intro C
  let a := openCornerAnchor F s
  let f' := C.bufferedWidths
  have hy : f 1 + w 0 ≤ L 1 := (Nat.le_add_right _ _).trans hY
  have hz : f 2 + w 1 ≤ L 2 := (Nat.le_add_right _ _).trans hZ
  have hBig (j : Fin 3) : f j ≤ f' j := by
    fin_cases j <;> simp [f', C, StartingColumnCollar.bufferedWidths]
  have hSmall (j : Fin 3) : f' j ≤ L j := by
    fin_cases j
    · exact hX
    · exact hy
    · exact hz
  let W := openCornerGInputChart a s f' L X.native.offset fat hSmall
    (fun j => (hF j).trans (hBig j)) hY hZ (fun j hj => by
      have h := X.native.transverse j hj
      have ht := Nat.mul_le_mul_left 3 hT
      exact (Nat.add_le_add_left ht _).trans (h.trans (hBig j)))
  have hRead : (openCornerArenas a s f' L).gTerminal = (C.far 0).finsetCells ∪ (C.far 1).finsetCells :=
    C.buffered_gTerminal_eq_far hy hz
  refine ⟨W.count, W.count_le, W.box, W.entrance, W.fat, W.disjoint, W.union_eq.trans hRead, ?_, W.connected⟩
  let A := (openCornerArenas a s f' L).gPiece 0
  let D := X.native.literalArmCore
  change FatRectangularFaceAdjacent (fat : ℤ) A D
  refine ⟨1, ?_, ?_⟩
  · cases hs : s 1 <;>
      simp [A, D, StackedPhysicalExit.literalArmCore, openCornerArenas, openCornerRect, openCornerBox, hs, a]
  · intro j hj
    have h := X.native.transverse j hj
    have hFit : (X.native.offset j : ℤ) + 3 * (T : ℤ) ≤ f' j := by
      exact_mod_cast h.trans (hBig j)
    have hOffset := Int.natCast_nonneg (X.native.offset j)
    have hT' := Int.natCast_nonneg T
    have hFat := Int.ofNat_le.mpr hT
    have hLower : A.lower j ≤ D.lower j := by
      cases hs : s j <;> fin_cases j <;> simp_all [A, D, StackedPhysicalExit.literalArmCore,
        openCornerArenas, openCornerRect, openCornerBox, a] <;> omega
    have hUpper : D.upper j ≤ A.upper j := by
      cases hs : s j <;> fin_cases j <;> simp_all [A, D, StackedPhysicalExit.literalArmCore,
        openCornerArenas, openCornerRect, openCornerBox, a]
    rw [min_eq_right hUpper, max_eq_right hLower]
    simp [D, StackedPhysicalExit.literalArmCore, openCornerBox_width, hj]
    omega

end ContinuousRectangleTilings


