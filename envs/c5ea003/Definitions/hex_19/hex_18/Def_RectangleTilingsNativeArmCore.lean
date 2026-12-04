-- Prove2me | Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
-- name    : RectangleTilingsNativeArmCore
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:38:26.07942+00:00
-- url     : https://prove2.me/theorems/1918d761-0130-5700-a164-c61e55a2dc42
-- title:
--   RectangleTilingsNativeArmCore

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_8e.hex_c5.Def_RectangleTilingsNativeCoreDelivery
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid

/-! The actual periodic core inside each native F or G arm. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

def nativeExitArm (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (axis : Fin 3) :
    HalfOpenLatticeBox 3 :=
  openCornerBox a s
    (fun j => if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else 0)
    (fun j => if j = axis then (openCornerReach f L axis : ℤ) else f j)





def StackedPhysicalExit.literalArmCore {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) : HalfOpenLatticeBox 3 :=
  openCornerBox (openCornerAnchor F s) s
    (fun j => if j = axis then (if axis = 0 then (f 0 : ℤ) else L 1) else E.offset j)
    (fun j => if j = axis then (openCornerReach f L axis : ℤ) else (E.offset j : ℤ) + 3 * (T : ℤ))

theorem StackedPhysicalExit.literalArmCore_periodic {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (M : ℕ) (hMT : M ∣ T)
    (j : Fin 3) (hj : j ≠ axis) :
    (M : ℤ) ∣ E.literalArmCore.upper j - E.literalArmCore.lower j := by
  have h : E.literalArmCore.upper j - E.literalArmCore.lower j = 3 * (T : ℤ) := by
    simp [StackedPhysicalExit.literalArmCore, openCornerBox_width, hj]
  rw [h]
  exact (Int.natCast_dvd_natCast.mpr hMT).mul_left 3

theorem FixedApertureBentExit.literalArmShell
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (fat : ℕ) (hAxis : axis ≠ 2) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hL : f 0 + fat ≤ L 0) :
    StraightCorridorShell (nativeExitArm (openCornerAnchor F s) s f L axis)
      X.native.literalArmCore axis (fat : ℤ) := by
  have hKind : axis = 0 ∨ axis = 1 := by fin_cases axis <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nativeExitArm, StackedPhysicalExit.literalArmCore, openCornerBox]
  · simp [nativeExitArm, StackedPhysicalExit.literalArmCore, openCornerBox]
  · have h0 : (f 0 : ℤ) + (fat : ℤ) ≤ L 0 := by exact_mod_cast hL
    have h1 : (fat : ℤ) ≤ f 1 := Int.ofNat_le.mpr hf
    rcases hKind with he | he <;> subst axis
    all_goals simp [nativeExitArm, openCornerReach, openCornerBox_width]; omega
  · intro j hj c
    have ⟨hA, _, hZ⟩ := X.transverse j hj
    have hOffset : (fat : ℤ) ≤ X.native.offset j :=
      Int.ofNat_le.mpr (hPad.trans ((Nat.le_add_right _ _).trans hA))
    have hLast : (X.native.offset j : ℤ) + 3 * (T : ℤ) + fat ≤ f j := by
      exact_mod_cast (Nat.le_trans (Nat.add_le_add_left hPad (X.native.offset j + 3 * T)) hZ)
    have hT' : (fat : ℤ) ≤ T := Int.ofNat_le.mpr hT
    cases hs : s j <;> rcases c with _ | b
    all_goals
      first
      | simp [annularGridInterval, StackedPhysicalExit.literalArmCore, openCornerBox, hj, hs]
        omega
      | cases b <;>
          simp [annularGridInterval, nativeExitArm, StackedPhysicalExit.literalArmCore,
            openCornerBox, hj, hs] <;> omega

def FixedApertureBentExit.literalArmCoreCover
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (M fat : ℕ) (hAxis : axis ≠ 2) (hT : fat ≤ T) (hPad : fat ≤ pad)
    (hf : fat ≤ f 1) (hL : f 0 + fat ≤ L 0) (hMT : M ∣ T) :
    CohortCoreCover M fat X.native.literalArmCore.finsetCells :=
  (X.literalArmShell fat hAxis hT hPad hf hL).coreCohortCover le_rfl
    (X.native.literalArmCore_periodic M hMT)

/-- The same actual physical aperture is used inside the arm and on
the external first link. The boxes share the full transverse face. -/
theorem FixedApertureBentExit.literalArmCore_joins_link
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut) :
    FatRectangularFaceAdjacent (3 * (T : ℤ)) X.native.literalArmCore X.native.outerLink := by
  let C := X.native.literalArmCore
  let B := X.native.outerLink
  refine ⟨axis, ?_, ?_⟩
  · cases hs : s axis <;>
      simp [StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
        openCornerGridExitLink, openCornerBox, hs]
  · intro j hj
    have hEq : C.lower j = B.lower j ∧ C.upper j = B.upper j := by
      cases hs : s j <;>
        simp [C, B, StackedPhysicalExit.literalArmCore, StackedPhysicalExit.outerLink,
          openCornerGridExitLink, openCornerBox, Nat.cast_mul, hj, hs]
    rw [← hEq.1, ← hEq.2, min_self, max_self]
    simp [StackedPhysicalExit.literalArmCore, openCornerBox_width, hj]

end ContinuousRectangleTilings


