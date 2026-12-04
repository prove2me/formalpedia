-- Prove2me | Definitions.hex_af.hex_dc.Def_RectangleTilingsNativeInputContact
-- name    : RectangleTilingsNativeInputContact
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:47:11.971461+00:00
-- url     : https://prove2.me/theorems/afdc6251-9a20-5328-a778-010ce28a5937
-- title:
--   RectangleTilingsNativeInputContact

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
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Attach each original terminal to its actual fixed-aperture core. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings

private theorem openCorner_contact_of_full_tangents {a : Site 3} {s : Fin 3 → Bool}
    {lo hi lo' hi' : Site 3} {i : Fin 3} {width : ℤ}
    (hPlane : hi i = lo' i)
    (hFit : ∀ j ≠ i, lo j ≤ lo' j ∧ hi' j ≤ hi j ∧ width ≤ hi' j - lo' j) :
    FatRectangularFaceAdjacent width (openCornerBox a s lo hi) (openCornerBox a s lo' hi') := by
  refine ⟨i, ?_, ?_⟩
  · cases hs : s i
    · exact Or.inl (by simp [openCornerBox, hs, hPlane])
    · exact Or.inr (by simp [openCornerBox, hs, hPlane])
  · intro j hj
    obtain ⟨hL, hU, hW⟩ := hFit j hj
    let A := openCornerBox a s lo hi
    let B := openCornerBox a s lo' hi'
    have hl : A.lower j ≤ B.lower j := by
      cases hs : s j <;> simp [A, B, openCornerBox, hs] <;> omega
    have hu : B.upper j ≤ A.upper j := by
      cases hs : s j <;> simp [A, B, openCornerBox, hs] <;> omega
    rw [min_eq_right hu, max_eq_right hl, openCornerBox_width]
    exact hW

def FixedApertureBentExit.literalFInputChart
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 0 cut)
    (width : ℕ) (hT : width ≤ T) (hF : ∀ j, width ≤ f j) :
    CohortInputBoxChart width (openCornerArenas (openCornerAnchor F s) s f L).footprint.finsetCells
      X.native.literalArmCore := by
  let a := openCornerAnchor F s
  let W := openCornerFInputChart a s f L 0 width hF (fun j hj => by
    have h := X.native.transverse j hj
    simp only [Pi.zero_apply, zero_add]
    omega)
  refine ⟨W.count, W.count_le, W.box, W.entrance, W.fat, W.disjoint, W.union_eq, ?_, W.connected⟩
  change FatRectangularFaceAdjacent (width : ℤ) (openCornerArenas a s f L).footprint X.native.literalArmCore
  unfold StackedPhysicalExit.literalArmCore openCornerArenas openCornerRect
  refine openCorner_contact_of_full_tangents (i := 0) ?_ ?_
  · rfl
  intro j hj
  have h := X.native.transverse j hj
  have h' : ((X.native.offset j : ℕ) : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast h
  have hw := Int.ofNat_le.mpr hT
  have ht := Int.natCast_nonneg (X.native.offset j)
  have hp : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
  rcases hj' with he | he <;> subst j
  all_goals simp_all; omega

def FixedApertureBentExit.literalGInputChart
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (width : ℕ) (hT : width ≤ T) (hF : ∀ j, width ≤ f j)
    (hL : ∀ j, f j ≤ L j) (hY : f 1 + width ≤ L 1) (hZ : f 2 + width ≤ L 2) :
    CohortInputBoxChart width (openCornerArenas (openCornerAnchor F s) s f L).gTerminal
      X.native.literalArmCore := by
  let a := openCornerAnchor F s
  let W := openCornerGInputChart a s f L 0 width hL hF hY hZ (fun j hj => by
    have h := X.native.transverse j hj
    simp only [Pi.zero_apply, zero_add]
    omega)
  refine ⟨W.count, W.count_le, W.box, W.entrance, W.fat, W.disjoint, W.union_eq, ?_, W.connected⟩
  change FatRectangularFaceAdjacent (width : ℤ) ((openCornerArenas a s f L).gPiece 0) X.native.literalArmCore
  unfold StackedPhysicalExit.literalArmCore openCornerArenas openCornerRect
  refine openCorner_contact_of_full_tangents (i := 1) ?_ ?_
  · rfl
  intro j hj
  have h := X.native.transverse j hj
  have h' : ((X.native.offset j : ℕ) : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast h
  have hw := Int.ofNat_le.mpr hT
  have ht := Int.natCast_nonneg (X.native.offset j)
  have hp : (0 : ℤ) ≤ T := Int.natCast_nonneg T
  have hj' : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
  rcases hj' with he | he <;> subst j
  all_goals simp_all; omega

end ContinuousRectangleTilings


