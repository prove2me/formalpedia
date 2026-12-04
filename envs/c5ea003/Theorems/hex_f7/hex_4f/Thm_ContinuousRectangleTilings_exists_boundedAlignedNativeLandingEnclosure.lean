-- Prove2me | Theorems.hex_f7.hex_4f.Thm_ContinuousRectangleTilings_exists_boundedAlignedNativeLandingEnclosure
-- name    : ContinuousRectangleTilings.exists_boundedAlignedNativeLandingEnclosure
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:54:10.29014+00:00
-- url     : https://prove2.me/theorems/f74f76cb-f47c-51df-b233-ee07fcf2f78d
-- title:
--   A bounded aligned native landing enclosure
-- statement:
--   An open-corner native track has a mesh-aligned inner landing room and a separately reserved farther receiver. The inner widths depend on the stated local track and mesh bounds, while the outer reserve may be chosen for the later lead search.
-- source:
--   Lean project Theorems/RectangleTilingsBoundedLandingEnclosure.lean, lines 39–128. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Bound the actual inner landing independently of its late outgoing ray. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_boundedAlignedNativeLandingEnclosure
    (a : Site 3) (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (T mesh fat extra landingDepth outerDepth : ℕ)
    (hT : 0 < T) (hMesh : 0 < mesh) (hFat : 0 < fat) (hFT : fat ≤ T)
    (hNear : ∀ j, openCornerAmbientLo a s G j = 0 ∨
      openCornerAmbientLo a s G j ≤ -(fat : ℤ) - (mesh : ℤ)) :
    let travel := extra + 4 * T + landingDepth
    (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) + (mesh : ℤ) +
      (if j = 2 then (outerDepth : ℤ) else 0) ≤ openCornerAmbientHi a s G j) →
    ∃ lo hi : Site 3, ∃ z : ℤ,
      let R := openCornerBox a s lo hi
      let plane := physicalChartCut a s 2 z
      R.IsNestedIn G ∧ (nativeFarReceiver R (s 2) outerDepth).IsNestedIn G ∧
      (∀ j, (lo j = 0 ∧ openCornerAmbientLo a s G j = 0) ∨ lo j + (fat : ℤ) ≤ 0) ∧
      (∀ j, (openCornerReach f L j : ℤ) + (travel : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (∀ j, R.upper j - R.lower j ≤ (openCornerReach f L j : ℤ) + travel + 2 * (fat : ℤ) + 2 * mesh) ∧
      (∀ j, (mesh : ℤ) ∣ physicalChartCut a s j (hi j)) ∧
      (∀ j, lo j = openCornerAmbientLo a s G j ∨ (mesh : ℤ) ∣ physicalChartCut a s j (lo j)) ∧
      (T : ℤ) ∣ plane ∧ nativeMeshWindow hi f L fat 2 z ∧
      (openCornerPaddedReach f L extra 2 : ℤ) + (T : ℤ) + 1 ≤ z ∧
      R.lower 2 < plane ∧ plane < R.upper 2 ∧
      ((landingDepth : ℤ) + (T : ℤ)) ≤ (if s 2 then plane - R.lower 2 else R.upper 2 - plane) := by sorry
