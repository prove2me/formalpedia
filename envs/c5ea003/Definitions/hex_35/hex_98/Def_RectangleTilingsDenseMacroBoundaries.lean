-- Prove2me | Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
-- name    : RectangleTilingsDenseMacroBoundaries
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:31:59.126281+00:00
-- url     : https://prove2.me/theorems/3598be89-0ed1-584b-b73f-524ec69d5703
-- title:
--   RectangleTilingsDenseMacroBoundaries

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
import Definitions.hex_41.hex_ed.Def_RectangleTilingsAmbientDenseMotion
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal boundaries for partially occupied dense macro grids. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle SparseDetours

def Boundary.macroSubset (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (occupied : Finset (Offset sizes)) (height : Offset sizes → ℕ) : Boundary a :=
  Boundary.ofIndexed a occupied (macroAnchorEmbedding p a ha sizes) height
    (fun {_} _ {_} _ hne => macroGridCells_pairwiseDisjoint p a ha sizes trivial trivial hne)

theorem Boundary.macroSubset_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (h : Offset sizes → ℕ) :
    (Boundary.macroSubset p a ha sizes I h).footprints =
      I.biUnion (fun o => (macroCellBox p a o).finsetCells) :=
  Boundary.ofIndexed_footprints _ _ _ _ _

theorem Boundary.macroSubset_regular_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (h : Offset sizes → ℕ) :
    (Boundary.macroSubset p a ha sizes I h).footprints =
      (I.map (macroCellIndex p a ha sizes).toEmbedding).biUnion
        (fun k => (regularBoxCell (macroGridBox p a sizes) a k).finsetCells) := by
  rw [Boundary.macroSubset_footprints]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hu⟩
    rw [macroCellBox_eq_regularCell p a ha sizes] at hu
    exact ⟨_, Finset.mem_map.mpr ⟨o, ho, rfl⟩, hu⟩
  · rintro ⟨k, hk, hu⟩
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hk
    refine ⟨o, ho, ?_⟩
    rwa [macroCellBox_eq_regularCell p a ha sizes]

theorem Boundary.macroSubset_fits (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (height : Offset sizes → ℕ) (base : Finset (Site 2)) (H : ℕ)
    (hbase : (macroGridBox p a sizes).finsetCells ⊆ base)
    (hH : ∀ i ∈ I, height i ≤ H) :
    (Boundary.macroSubset p a ha sizes I height).Fits base H := by
  apply Boundary.ofIndexed_fits
  intro i hi
  refine ⟨hH i hi, ?_⟩
  have hsub := regularBoxCell_subset (macroGridBox p a sizes) a ha (macroGrid_thick p a sizes)
    (macroCellIndex p a ha sizes i)
  rw [← macroCellBox_eq_regularCell p a ha sizes] at hsub
  exact hsub.trans hbase

end ContinuousRectangleTilings.ParticleBoundaryStages


