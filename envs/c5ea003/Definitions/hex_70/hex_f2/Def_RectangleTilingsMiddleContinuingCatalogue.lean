-- Prove2me | Definitions.hex_70.hex_f2.Def_RectangleTilingsMiddleContinuingCatalogue
-- name    : RectangleTilingsMiddleContinuingCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:47.683597+00:00
-- url     : https://prove2.me/theorems/70f24c48-a120-5f21-9213-4262c5c34b22
-- title:
--   RectangleTilingsMiddleContinuingCatalogue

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select the real continuing enclosure catalogue before the native
spine. Its registry can contain all literal parked terminal footprints
and all original physical owners. Both cap contacts and arbitrary long
raw normal spans are retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

structure MiddleContinuingCatalogue {ι κ : Type} (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw : ι → HalfOpenLatticeBox 3)
    (J : Finset κ) (registered : κ → HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ) (height C fine registeredGap : ℕ) where
  E : ι → HalfOpenLatticeBox 3
  contains : ∀ p ∈ I, (raw p).IsNestedIn (E p)
  phased : ∀ p ∈ I, (E p).IsNestedIn A ∧
    max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
    min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
    ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j
  targetGeometry : ∀ p ∈ I, (E p).IsNestedIn A ∧
    (∀ j ≠ r.1, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
    (∀ j ≠ r.1, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
      ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
    (∀ j ≠ r.1, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)
  grid : ∀ p ∈ I, ∀ j ≠ r.1,
    (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (A.lower j) fine ∧
    (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (A.lower j) fine
  pair : (I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)
  avoids : ∀ p ∈ I, ∀ q ∈ J, (E p).SeparatedBy (registered q) (registeredGap : ℤ)
  raw_subset : (I.biUnion fun p => (raw p).finsetCells) ⊆ (I.biUnion fun p => (E p).finsetCells)
  shell : FiniteRegionTiling P (extrudedRegion movie time height
    ((I.biUnion fun p => (E p).finsetCells) \ (I.biUnion fun p => (raw p).finsetCells)))



end ContinuousRectangleTilings


