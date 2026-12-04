-- Prove2me | Theorems.hex_df.hex_da.Thm_ContinuousRectangleTilings_AuxiliaryBasePrimitiveCover_exists_wallSplit_with_indexed_minimum_splitMargins
-- name    : ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_wallSplit_with_indexed_minimum_splitMargins
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:33:49.81487+00:00
-- url     : https://prove2.me/theorems/dfda522e-bcdf-5f51-b098-27c5025d3a88
-- title:
--   Splitting a primitive cover with independently specified end margins
-- statement:
--   For a bounded auxiliary cover contained in the ambient box, each literal primitive has its own minimum normal width and an early wall condition. With the stated late room assumption, the theorem splits it into at most two pieces preserving its phase and width minimum. Each piece has a normal end at the requested distance from the ambient wall.
-- source:
--   Lean project Theorems/RectangleTilingsIndependentFarOutletSplit.lean, lines 71–161. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Refine normal outlets after the final collector grid is selected.
Early wall contacts remain literal, and each primitive produces at most
two same-phase pieces regardless of the requested late far distance. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

section
namespace ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover
end ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover
open ContinuousRectangleTilings
open ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover

theorem ContinuousRectangleTilings.AuxiliaryBasePrimitiveCover.exists_wallSplit_with_indexed_minimum_splitMargins {M transverse bound wall far : ℕ} {U : Finset (Site 3)}
    (C : AuxiliaryBasePrimitiveCover M transverse bound U) (A : HalfOpenLatticeBox 3)
    (minimum : Fin C.count → ℕ)
    (hM : 0 < M) (hTransverse : 0 < transverse) (hMinimum : ∀ p, 0 < minimum p) (hFarPos : 0 < far)
    (hNormal : ∀ p, (minimum p : ℤ) ≤ (C.box p).upper (C.normal p) - (C.box p).lower (C.normal p))
    (hAmbient : U ⊆ A.finsetCells)
    (hRoom : ∀ p, let j := C.normal p
      2 * (far : ℤ) + 2 * ((max (max (minimum p) wall) far : ℕ) : ℤ) + (M : ℤ) ≤ A.upper j - A.lower j)
    (hWall : ∀ p, (C.box p).NormalWallMargins A (C.normal p) wall) :
    ∃ D : AuxiliaryBasePrimitiveCover M transverse (2 * bound) U,
      ∃ origin : Fin D.count → Fin C.count,
        (∀ q, D.normal q = C.normal (origin q) ∧ (D.box q).IsNestedIn (C.box (origin q)) ∧
          (D.box q).lower (D.normal q) ≡ (C.box (origin q)).lower (D.normal q) [ZMOD (M : ℤ)]) ∧
        (∀ q, (D.box q).NormalWallMargins A (D.normal q) wall) ∧
        (∀ q, (minimum (origin q) : ℤ) ≤ (D.box q).upper (D.normal q) - (D.box q).lower (D.normal q)) ∧
        ∀ q, (far : ℤ) ≤ (D.box q).lower (D.normal q) - A.lower (D.normal q) ∨
          (far : ℤ) ≤ A.upper (D.normal q) - (D.box q).upper (D.normal q) := by sorry
