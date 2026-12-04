-- Prove2me | Definitions.hex_a5.hex_5f.Def_RectangleTilingsChosenRunVector
-- name    : RectangleTilingsChosenRunVector
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:31:24.236479+00:00
-- url     : https://prove2.me/theorems/a55f0b5a-b7e1-5cb0-a685-7e1bab205aee
-- title:
--   RectangleTilingsChosenRunVector

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_9d.hex_d3.Def_RectangleTilingsChosenClassRunPackets
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The complete actual owner vector of a coherently selected run

Normal owner invariance makes the bottom owner list complete for the
whole literal rod. The lifted route then gives an exact vector identity
at every coarse box, including boxes outside that list.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem NormalOwnerInvariant.slots_eq_bottom {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d} {B : HalfOpenLatticeBox d} {i : Fin d}
    (h : NormalOwnerInvariant F x B i) (hheight : B.lower i < B.upper i) :
    actualCarrierSlots F x (runGeometryCells B) =
      actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))) := by
  ext D
  constructor
  · intro hD
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
    have huB := (mem_runGeometryCells B u).mp hu
    let v := Function.update u i (B.lower i)
    have hvB : v ∈ B.cells := by
      intro j
      by_cases hji : j=i
      · subst j
        simpa only [v, Function.update_self] using (And.intro (le_refl (B.lower i)) hheight)
      · simpa only [v, Function.update_of_ne hji] using huB j
    have hvSlice : v ∈ runGeometryCells (literalSliceBox B i (B.lower i)) := by
      apply (mem_runGeometryCells _ _).mpr
      exact (mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hheight⟩ v).mpr ⟨hvB, Function.update_self _ _ _⟩
    have he : F.boxAt x u = F.boxAt x v := h u huB v hvB (fun j hji => by simp only [v, Function.update_of_ne hji])
    exact Finset.mem_image.mpr ⟨v, hvSlice, he.symm⟩
  · intro hD
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_image.mpr ⟨u, (mem_runGeometryCells B u).mpr
      (((mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hheight⟩ u).mp ((mem_runGeometryCells _ _).mp hu)).1), rfl⟩

theorem WholeClassRunTuple.full_actual_owner_cover
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    actualCarrierSlots F x (runGeometryCells ((data.route i hi).region.translate anchor)) =
      Finset.univ.image (fun D => (((data.route i hi).owner D).translate anchor)) := by
  have hheight : ((data.route i hi).region.translate anchor).lower i < ((data.route i hi).region.translate anchor).upper i := by
    have h := (data.route i hi).region_positive i
    change anchor i+(data.route i hi).region.lower i < anchor i+(data.route i hi).region.upper i
    omega
  have h := (data.normalOwnerInvariant F margin hexcl hmesh hreach x anchor hreal i hi).slots_eq_bottom hheight
  have hs := literalSliceBox_translate (data.route i hi).region anchor i ((data.route i hi).region.lower i)
  change literalSliceBox ((data.route i hi).region.translate anchor) i (((data.route i hi).region.translate anchor).lower i) =
    ((data.route i hi).bottom).translate anchor at hs
  rw [hs, runGeometryCells_translate_image (data.route i hi).bottom anchor] at h
  exact h.trans ((data.route i hi).routing_owner_cover F x anchor (hreal.2 i hi))



end ContinuousRectangleTilings


