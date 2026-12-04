-- Prove2me | Theorems.hex_05.hex_3f.Thm_ContinuousRectangleTilings_realizedNativeCap_mixed_guards
-- name    : ContinuousRectangleTilings.realizedNativeCap_mixed_guards
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:50:50.592552+00:00
-- url     : https://prove2.me/theorems/053fdb9d-623f-5bb0-9389-a95506f52f17
-- title:
--   Mixed guards between native and cap receivers
-- statement:
--   Realized native receivers and their enclosing stock are separated by the requested guard from the actual cap receiver seeds and escape cells. The result uses the stated lower and upper cap band bounds and the permitted native wall contacts.
-- source:
--   Lean project Theorems/RectangleTilingsRealizedNativeCapMixedGuards.lean, lines 26–153. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_78.hex_10.Def_RectangleTilingsMixedProducerGuardAssembly
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_55.hex_fd.Def_RectangleTilingsBilateralInsetCapProducerGuards
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_3d.hex_ef.Def_RectangleTilingsCapRelayNeighborhoods
import Definitions.hex_78.hex_f1.Def_RectangleTilingsCapLeadTopologyRegistry
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Combine actual native host growth and the active-clear fields of
the two real cap partitions into the four mixed collector guard fields. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open SparseDetours TerminalEscapes
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 3)} {A : HalfOpenLatticeBox 3} {B : HalfOpenLatticeBox 2}
  {I : Finset ι} {R : ι → HalfOpenLatticeBox 3} {phase : Site 2} {mesh : ℕ} {lo hi : ℤ}
  (L : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh lo (phaseCapSideDepth A lo hi false) false)
  (U : InsetLiteralCapPartition P (tailLatticeBox A) B I R phase mesh hi (phaseCapSideDepth A lo hi true) true)

local notation "CapIndex" => InsetCapProducerIndex L U
local notation "corner" => insetCapProducerCorner L U
local notation "upperAt" => insetCapProducerUpper L U
local notation "cutAt" => insetCapProducerCut L U

theorem ContinuousRectangleTilings.realizedNativeCap_mixed_guards {M a capK capGap : ℕ}
    (native physical : κ → HalfOpenLatticeBox 3) (nativeWindow : κ → HalfOpenLatticeBox 2)
    (nativeK nativeGap : κ → ℕ) (nativeX : ∀ i, ExteriorReceiver P M a (nativeK i) (nativeGap i) (native i))
    (nativeEntry : κ → ι) (hEntry : ∀ i, nativeEntry i ∈ I ∧ R (nativeEntry i) = native i)
    (q : CapIndex → Site 2) (band : CapIndex → ℤ) (envelope : CapIndex → HalfOpenLatticeBox 2)
    (height wide lead outputHeight guard : ℕ) (lowerBand upperBand : EventInterval)
    (reach bandReach normalMargin growth rim : ℤ) (seedDepth : ℕ)
    (capX : ∀ i, ExteriorReceiver P M a capK capGap
      (capEscapeLeadTail (q i) (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)))
    (hLo : A.lower 0 ≤ lo) (hHi : hi ≤ A.upper 0) (hMesh : 0 < mesh)
    (hLower : lo ≤ lowerBand.lower) (hUpper : upperBand.upper ≤ hi)
    (hBand : ∀ i, if upperAt i then
      upperBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ upperBand.upper
      else lowerBand.lower ≤ band i ∧ band i + ((height + lead + outputHeight : ℕ) : ℤ) ≤ lowerBand.upper)
    (hBandReach : lowerBand.upper ≤ A.lower 0 + bandReach ∧ A.upper 0 - bandReach ≤ upperBand.lower)
    (hNative : ∀ i, (physical i).IsNestedIn (native i) ∧ (native i).IsNestedIn A)
    (hPositive : ∀ i j, (native i).lower j < (native i).upper j)
    (hNativeWindow : ∀ i, (nativeWindow i).IsNestedIn (tailLatticeBox (native i)))
    (hGrow : ∀ i, (physical i).lower 0 - (native i).lower 0 ≤ growth ∧
      (native i).upper 0 - (physical i).upper 0 ≤ growth)
    (hPhysicalWalls : ∀ i,
      ((physical i).lower 0 = A.lower 0 ∨ A.lower 0 + growth + normalMargin ≤ (physical i).lower 0) ∧
      ((physical i).upper 0 = A.upper 0 ∨ (physical i).upper 0 + growth + normalMargin ≤ A.upper 0))
    (hLateralWalls : ∀ i (j : Fin 2),
      ((native i).lower j.succ = A.lower j.succ ∨ rim ≤ (native i).lower j.succ - A.lower j.succ) ∧
      ((native i).upper j.succ = A.upper j.succ ∨ rim ≤ A.upper j.succ - (native i).upper j.succ))
    (hRim : reach + (guard : ℤ) ≤ rim) (hMargin : bandReach + (guard : ℤ) + (seedDepth : ℤ) ≤ normalMargin)
    (hDepth : ∀ i, a * M + nativeGap i ≤ seedDepth)
    (hNear : ∀ i, NearSameCapCorner (tailLatticeBox A) (corner i) (envelope i) reach)
    (hCapRef : ∀ i, (capX i).reflected = upperAt i)
    (hEnvelope : ∀ i v, (tailLatticeBox (capEscapeLeadCell (corner i) (q i) (cutAt i)
      (capEscapeTurnStart (band i) lead outputHeight (upperAt i)) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2)) v)).IsNestedIn (envelope i))
    (hLead : a * M + capGap ≤ lead) (hOutput : a * M + capGap ≤ outputHeight)
    (hShape : ∀ b : Bool, ∀ r ∈ I,
      let cap := inwardCapPrism (phaseCapSideCut lo hi b) (phaseCapSideDepth A lo hi b) (!b) (tailLatticeBox A)
      ((R r).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R r).lower 0) ∨
        (R r).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R r).upper 0) :
    let z := fun i => capEscapeTurnStart (band i) lead outputHeight (upperAt i)
    let cell := fun i => capEscapeTopologyCell (corner i) (q i) (cutAt i) (z i) height wide lead (upperAt i)
      (decide ((corner i).lower 1 = A.lower 2))
    let nativeSeed := fun i => producerWindowSeed (nativeX i) (nativeWindow i)
    let capSeed := fun i => producerWindowSeed (capX i) (square wide (q i))
    ∀ i j,
      (nativeSeed i).SeparatedBy (capSeed j) (guard : ℤ) ∧
      (∀ v, (nativeSeed i).SeparatedBy (cell j v) (guard : ℤ)) ∧
      (capSeed j).SeparatedBy (native i) (guard : ℤ) ∧
      (∀ v, (native i).SeparatedBy (cell j v) (guard : ℤ)) := by sorry
