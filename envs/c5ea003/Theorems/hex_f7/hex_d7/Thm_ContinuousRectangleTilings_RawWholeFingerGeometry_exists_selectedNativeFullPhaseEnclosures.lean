-- Prove2me | Theorems.hex_f7.hex_d7.Thm_ContinuousRectangleTilings_RawWholeFingerGeometry_exists_selectedNativeFullPhaseEnclosures
-- name    : ContinuousRectangleTilings.RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:54:54.92259+00:00
-- url     : https://prove2.me/theorems/f7d7e540-eff8-51f2-a75b-d9a08b094f71
-- title:
--   Full-phase enclosures for selected native endpoint rooms
-- statement:
--   Given the actual selected placement of native rooms and the stated lateral room, phase, mesh and padding bounds, there are enclosures that contain the native hulls and original physical boxes. The enclosures retain the native normal endpoints and use the specified trimmed grid cuts transversely. They obey the bounded growth, ambient clearance and shoulder limits.
-- source:
--   Lean project Theorems/RectangleTilingsSelectedNativeFullPhaseEnclosures.lean, lines 15–98.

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose a full native producer around the actual first path, using the
same lateral phase as the cap partition and later collector. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.RawWholeFingerGeometry.exists_selectedNativeFullPhaseEnclosures
    {κ ι : Type} [Fintype κ] {firstMesh : ℕ+} {bound capDepth period : ℕ} {A : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry firstMesh bound capDepth A physical room lo hi phase period)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse A) lo hi phase
      N K firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin length q y level spineY)
    (lateralPhase : Site 3) (mesh pad rim : ℕ) (hMesh : 0 < mesh) (hPad : mesh ≤ pad) (hRim : 2 * mesh ≤ rim)
    (hBound : ∀ i j, (physical i).upper j - (physical i).lower j ≤ (bound : ℤ)) :
    let H := wholeNativeEnclosure firstMesh room q y
    let expansion := 3 * (wholeFingerExpansion firstMesh capDepth : ℤ) +
      RodTerminalEscapes.radius N K firstMesh (wholeFingerWidth bound firstMesh capDepth) firstMesh gap margin
    let total := expansion + ((pad + mesh : ℕ) : ℤ)
    (∀ j ≠ (0 : Fin 3), (bound : ℤ) + 2 * expansion < A.upper j - A.lower j) →
    (∀ i j, j ≠ (0 : Fin 3) →
      ((physical i).lower j = A.lower j ∨ total + (rim : ℤ) ≤ (physical i).lower j - A.lower j) ∧
      ((physical i).upper j = A.upper j ∨ total + (rim : ℤ) ≤ A.upper j - (physical i).upper j)) →
    ∃ (E : κ → HalfOpenLatticeBox 3) (corner : κ → Fin 2 → Bool),
      (∀ i, (physical i).IsNestedIn (H i) ∧ (H i).IsNestedIn (E i) ∧ (E i).IsNestedIn A) ∧
      (∀ i, (E i).lower 0 = (room i).lower 0 ∧ (E i).upper 0 = (room i).upper 0) ∧
      (∀ i j, (physical i).lower j - (E i).lower j ≤ total ∧ (E i).upper j - (physical i).upper j ≤ total) ∧
      (∀ i (j : Fin 2), let k := j.succ
        (((E i).lower k = (H i).lower k ∧ (H i).lower k = A.lower k) ∨ (pad : ℤ) ≤ (H i).lower k - (E i).lower k) ∧
        (((E i).upper k = (H i).upper k ∧ (H i).upper k = A.upper k) ∨ (pad : ℤ) ≤ (E i).upper k - (H i).upper k) ∧
        ((E i).lower k = A.lower k ∨ (rim : ℤ) ≤ (E i).lower k - A.lower k) ∧
        ((E i).upper k = A.upper k ∨ (rim : ℤ) ≤ A.upper k - (E i).upper k) ∧
        (E i).lower k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) mesh ∧
        (E i).upper k ∈ wallTrimmedGridCuts (A.lower k) (A.upper k) (lateralPhase k) mesh ∧
        (if corner i j then (E i).lower k + (pad : ℤ) ≤ (H i).lower k
          else (H i).upper k + (pad : ℤ) ≤ (E i).upper k) ∧
        (H i).upper k - (H i).lower k + (pad : ℤ) ≤ (E i).upper k - (E i).lower k) := by sorry
