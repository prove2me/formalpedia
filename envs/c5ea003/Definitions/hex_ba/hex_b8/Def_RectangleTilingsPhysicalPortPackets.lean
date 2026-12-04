-- Prove2me | Definitions.hex_ba.hex_b8.Def_RectangleTilingsPhysicalPortPackets
-- name    : RectangleTilingsPhysicalPortPackets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:46:25.592392+00:00
-- url     : https://prove2.me/theorems/bab8ecea-e44c-5941-a831-9ff7131facc8
-- title:
--   RectangleTilingsPhysicalPortPackets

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Definitions.hex_e5.hex_28.Def_RectangleTilingsSideContactStage
import Definitions.hex_fe.hex_73.Def_RectangleTilingsTerminalDensePackets
import Definitions.hex_eb.hex_73.Def_RectangleTilingsConstructedContactFamily
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_eb.hex_01.Def_RectangleTilingsSidePortEmission
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries

/-! Read off the local transfer packets from literal physical port boundaries. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours OrientedCarrierTransfer RealizedParticleReplacement

/-- The local controller takes an offset-indexed packet. Retain the
height at each actual anchor of a whole carrier. -/
def fullPhysicalPortPacket (origin : Site 2) (a : ℕ) (sizes : Box 2)
    (height : Site 2 → ℕ) : Packet sizes where
  origin := origin
  occupied := Finset.univ
  height o := height (macroCellAnchor origin a o)

theorem fullPhysicalPortPacket_agrees (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (height : Site 2 → ℕ) (S : Boundary a)
    (hA : S.anchors = (Boundary.ofMacroGrid origin a ha sizes 0).anchors)
    (hHeight : ∀ p ∈ S.anchors, S.height p = height p) :
    ((fullPhysicalPortPacket origin a sizes height).boundary a ha).Agrees S := by
  let packet := fullPhysicalPortPacket origin a sizes height
  let B := packet.boundary a ha
  have hAnchors : B.anchors = (Boundary.ofMacroGrid origin a ha sizes 0).anchors :=
    (macroSubset_univ_agrees_macro origin a ha sizes 0).1
  refine ⟨hAnchors.trans hA.symm, ?_⟩
  intro u hu
  have hUS : u ∈ S.anchors := (hAnchors.trans hA.symm) ▸ hu
  change u ∈ Finset.univ.map (macroAnchorEmbedding origin a ha sizes) at hu
  obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hu
  have hB : B.height (macroAnchorEmbedding origin a ha sizes o) = height (macroCellAnchor origin a o) := by
    change (Boundary.macroSubset origin a ha sizes Finset.univ packet.height).height
      (macroAnchorEmbedding origin a ha sizes o) = packet.height o
    exact Boundary.ofIndexed_height _ _ _ _ _ _
  exact hB.trans (hHeight _ hUS).symm

theorem fullPhysicalPortPacket_agrees_bottom (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (height : ℕ) :
    ((fullPhysicalPortPacket origin a sizes (fun _ => height)).boundary a ha).Agrees
      (Boundary.ofMacroGrid origin a ha sizes height) :=
  fullPhysicalPortPacket_agrees origin a ha sizes _ _ rfl (fun _ _ => rfl)

theorem fullPhysicalPortPacket_agrees_side (origin : Site 2) (a : ℕ) (ha : 0 < a)
    (sizes : Box 2) (F : Finset (Site 2)) (front depth : ℕ) :
    ((fullPhysicalPortPacket origin a sizes
      (fun p => if (square a p).finsetCells ⊆ F then front + depth else front)).boundary a ha).Agrees
      (sidePortCarrierBoundary origin a ha sizes F front depth) :=
  fullPhysicalPortPacket_agrees origin a ha sizes _ _ rfl (fun _ _ => rfl)



end ContinuousRectangleTilings


