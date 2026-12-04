-- Prove2me | Definitions.hex_a9.hex_3a.Def_RectangleTilingsParticleTransportStages
-- name    : RectangleTilingsParticleTransportStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:31:56.835485+00:00
-- url     : https://prove2.me/theorems/a93a1d75-4856-5324-bf96-77b600950af9
-- title:
--   RectangleTilingsParticleTransportStages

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
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! # Positive stages for the indexed two-leg transport plan -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings.ParticleTransportStages

open SparseDetours SparseDetourStages ParticleBoundaryStages ParticleTransportPlan
open scoped Classical

variable {N : ℕ}





theorem erase_disjoint {a : ℕ} {f : Fin N ↪ Site 2}
    (hf : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      fun i => (square a (f i)).finsetCells) (active : Fin N) :
    (((Finset.univ : Finset (Fin N)).erase active) : Set (Fin N)).PairwiseDisjoint
      fun i => (square a (f i)).finsetCells := by
  intro i _ j _ hij
  exact hf (Finset.mem_univ _) (Finset.mem_univ _) hij

theorem PositiveBoundaryStage.of_agrees {a H : ℕ} {P : Finset (Box 3)}
    {base : Finset (Site 2)} {S T U V : Boundary a} {X : Finset (Site 3)} {start : ℤ}
    (hstage : PositiveBoundaryStage P base S T X start H)
    (hS : S.Agrees U) (hT : T.Agrees V) :
    PositiveBoundaryStage P base U V X start H := by
  refine ⟨hS.fits hstage.inputFits, hT.fits hstage.outputFits, hstage.extraSubset, ?_, ?_, ?_⟩
  · rw [← hS.prefix, ← hT.tail]
    exact hstage.reservesDisjoint
  · rw [← hS.prefix, ← hT.tail]
    exact hstage.extrasDisjoint
  · simpa only [stageRegion, ← hS.prefix, ← hT.tail] using hstage.tile



def pathEmbedding {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (t : ℕ) : Fin N ↪ Site 2 :=
  ⟨configuration p R.anchor q t, separated_injective ha (configuration_separated R hp hq t)⟩

theorem pathDisjoint {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (t : ℕ) :
    ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      fun i => (square a (pathEmbedding R ha hp hq t i)).finsetCells := by
  intro i _ j _ hij
  exact (configuration_separated R hp hq t i j hij).disjoint_finsetCells (Int.natCast_nonneg _)

def inputBoundary {ι : Type*} {p q : Fin N → Site 2}
    {base : HalfOpenLatticeBox 2} {F : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    {a S M : ℕ} (R : FreshParking p q base F O a S M) (ha : 0 < a)
    (hp : Separated a S p) (hq : Separated a S q) (h : Fin N → ℕ) (t : ℕ) : Boundary a :=
  Boundary.ofIndexed a Finset.univ (pathEmbedding R ha hp hq t) h (pathDisjoint R ha hp hq t)















theorem separated_mono {A B : HalfOpenLatticeBox 2} {s t : ℤ}
    (h : A.SeparatedBy B s) (hst : t ≤ s) : A.SeparatedBy B t := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

theorem stationaryGeometry_of_indexed {a C g S : ℕ} {base : HalfOpenLatticeBox 2}
    (I : Finset (Fin N)) (f : Fin N ↪ Site 2) (h : Fin N → ℕ)
    (hd : (I : Set (Fin N)).PairwiseDisjoint fun i => (square a (f i)).finsetCells)
    (hCa : C ≤ a) (hCg : C ≤ g) (hCS : 6 * C ≤ S)
    (hbase : ∀ j, (C : ℤ) ≤ base.upper j - base.lower j)
    (hm : ∀ i, BoundaryMargin a g base (f i)) (hs : Separated a S f) :
    StationaryGeometry C base (Boundary.ofIndexed a I f h hd).anchors (square a) := by
  have hCa' : (C : ℤ) ≤ a := by exact_mod_cast hCa
  have hCg' : (C : ℤ) ≤ g := by exact_mod_cast hCg
  have hCS' : 6 * (C : ℤ) ≤ S := by exact_mod_cast hCS
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    intro j
    have hh := hm i j
    change base.lower j ≤ f i j ∧ f i j ≤ f i j + (a : ℤ) ∧ f i j + a ≤ base.upper j
    constructor
    · omega
    · constructor <;> omega
  · intro t ht j
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    change (C : ℤ) ≤ f i j + (a : ℤ) - f i j
    omega
  · intro t ht j
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    have hh := hm i j
    right
    change (C : ℤ) ≤ f i j - base.lower j
    omega
  · intro t ht j
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    have hh := hm i j
    right
    change (C : ℤ) ≤ base.upper j - (f i j + (a : ℤ))
    omega
  · intro t ht s hs' hts
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hs'
    exact separated_mono (hs i j (fun he => hts (congrArg f he))) hCS'







theorem stageOffset_constant (H n : ℕ) : stageOffset (fun _ => H) n = n * H := by
  simp [stageOffset]



end ContinuousRectangleTilings.ParticleTransportStages


