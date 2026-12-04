-- Prove2me | Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
-- name    : RectangleTilingsReindexFiniteTiling
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:54:29.453227+00:00
-- url     : https://prove2.me/theorems/b718a544-4e90-545a-847e-6b7b030594eb
-- title:
--   RectangleTilingsReindexFiniteTiling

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Reorder coordinates of a literal finite tiling and its geometry. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

def HalfOpenLatticeBox.reindex (B : HalfOpenLatticeBox n) (e : Fin m ≃ Fin n) : HalfOpenLatticeBox m :=
  ⟨reindexSite e B.lower, reindexSite e B.upper⟩

def reindexRegion (e : Fin m ≃ Fin n) (U : Finset (Site n)) : Finset (Site m) :=
  U.map (reindexSite e).toEquiv.toEmbedding

@[simp] theorem mem_reindexRegion (e : Fin m ≃ Fin n) (U : Finset (Site n)) (u : Site m) :
    u ∈ reindexRegion e U ↔ (reindexSite e).symm u ∈ U := by
  change u ∈ U.map (reindexSite e).toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hu
    exact ⟨(reindexSite e).symm u, hu, (reindexSite e).apply_symm_apply u⟩

theorem HalfOpenLatticeBox.reindex_finsetCells (B : HalfOpenLatticeBox n) (e : Fin m ≃ Fin n) :
    (B.reindex e).finsetCells = reindexRegion e B.finsetCells := by
  ext u
  rw [mem_reindexRegion, HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h i
    simpa [HalfOpenLatticeBox.reindex] using h (e.symm i)
  · intro h i
    simpa [HalfOpenLatticeBox.reindex] using h (e i)





def AnchoredBox.reindex {P : Finset (Box n)} (A : AnchoredBox P) (e : Fin m ≃ Fin n) :
    AnchoredBox (reindexPalette e P) where
  tile := ⟨reindexBox e A.tile.val, Finset.mem_map.mpr ⟨A.tile.val, A.tile.property, rfl⟩⟩
  anchor := reindexSite e A.anchor





@[simp] theorem reindexPalette_symm_reindex (e : Fin m ≃ Fin n) (P : Finset (Box n)) :
    reindexPalette e.symm (reindexPalette e P) = P := by
  unfold reindexPalette
  rw [Finset.map_map]
  have h : (reindexBoxEmbedding e).trans (reindexBoxEmbedding e.symm) = Function.Embedding.refl (Box n) := by
    ext R i
    simp [reindexBoxEmbedding, reindexBox]
  rw [h, Finset.map_refl]

@[simp] theorem reindexRegion_symm_reindex (e : Fin m ≃ Fin n) (U : Finset (Site n)) :
    reindexRegion e.symm (reindexRegion e U) = U := by
  ext u
  simp only [mem_reindexRegion]
  have h : (reindexSite e).symm ((reindexSite e.symm).symm u) = u := by
    funext i
    simp
  rw [h]



end ContinuousRectangleTilings


