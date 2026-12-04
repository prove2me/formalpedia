-- Prove2me | Definitions.hex_07.hex_1a.Def_RectangleTilingsRepresentativeMacroCurrent
-- name    : RectangleTilingsRepresentativeMacroCurrent
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:58:53.929488+00:00
-- url     : https://prove2.me/theorems/071ad417-61dd-54ae-b1b1-8a49c5ef929d
-- title:
--   RectangleTilingsRepresentativeMacroCurrent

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
import Definitions.hex_c5.hex_06.Def_RectangleTilingsTaggedMacroCurrent
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses

/-!
# Exact finite current indexed by completed-carrier lower corners

Each completed class has a unique literal lower-corner index. Finite-region
currents can therefore use the same representatives as the actual owner
catalogues, with no quotient-class multiplicity and no lost phase.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_mergedLowerCorner {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u : Site d) :
    ∃ r, MergedLowerCorner mark r ∧ MacroMergeEquivalent mark u r := by
  obtain ⟨B, _, _, hclass⟩ := macroMergeClass_is_finite_block hexcl u
  have hu := (hclass u).mpr (MacroMergeEquivalent.refl _ _)
  have hr : B.Contains B.lower := fun i => ⟨le_rfl, (hu i).1.trans (hu i).2⟩
  have hur := (hclass B.lower).mp hr
  refine ⟨B.lower, ?_, hur⟩
  intro w hw i
  exact ((hclass w).mpr (hur.trans hw) i).1

def canonicalMergedLower {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u : Site d) : Site d :=
  (exists_mergedLowerCorner hexcl u).choose





def regionLowerCornerRepresentatives {d : ℕ} (R : Box d) (phase : Offset R)
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d)) : Finset (Site d) :=
  S.image (fun z => canonicalMergedLower hexcl (periodicGridEquiv R phase z).1)











end ContinuousRectangleTilings


