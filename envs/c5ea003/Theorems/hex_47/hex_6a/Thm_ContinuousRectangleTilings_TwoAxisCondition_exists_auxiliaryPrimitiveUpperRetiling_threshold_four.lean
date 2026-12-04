-- Prove2me | Theorems.hex_47.hex_6a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_auxiliaryPrimitiveUpperRetiling_threshold_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:32:58.441485+00:00
-- url     : https://prove2.me/theorems/476a4df7-a3d2-5e17-959f-8b9f947be8e8
-- title:
--   An upper-face export from a positive periodic primitive
-- statement:
--   Above a uniform width threshold, the extrusion of an auxiliary periodic primitive can be tiled by original tiles except for one bounded rectangular export on the upper movie face. The export retains the original periodic support and has exactly the charge of the extrusion.
-- source:
--   Lean project Theorems/RectangleTilingsAuxiliaryBaseCompiler.lean, lines 415–511. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# The auxiliary palette for upper base bands

Every auxiliary bar has one original-period side. The other two sides
are picked independently from two coprime lengths. Its charge ideal is
the original-period rod ideal, and every coordinate projection is positive
on sufficiently large rectangles.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators























































open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_auxiliaryPrimitiveUpperRetiling_threshold_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (B : HalfOpenLatticeBox 3) (normal : Fin 3)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      AuxiliaryPeriodicPrimitive M minimum B normal → minimum ≤ height →
      ∃ Q : HalfOpenLatticeBox 4,
        let support := movie.succAbove normal
        let full := extrudedRegion movie start height B.finsetCells
        Q.lower support = B.lower normal ∧ Q.upper support = B.upper normal ∧
        Q.upper movie = start + (height : ℤ) ∧
        (∀ j ≠ support, 0 < Q.upper j - Q.lower j ∧ Q.upper j - Q.lower j ≤ (minimum : ℤ)) ∧
        Q.finsetCells ⊆ full ∧ FiniteRegionTiling P (full \ Q.finsetCells) ∧
        finiteRegionCharge P Q.finsetCells = finiteRegionCharge P full := by sorry
