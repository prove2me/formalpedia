-- Prove2me | Theorems.hex_97.hex_0b.Thm_ContinuousRectangleTilings_FixedApertureBentExit_trackPlane_classification
-- name    : ContinuousRectangleTilings.FixedApertureBentExit.trackPlane_classification
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:39:30.432011+00:00
-- url     : https://prove2.me/theorems/970bbb4e-52cd-5bdc-a6a7-59ab4406a1e3
-- title:
--   Endpoint classification of a fixed native track
-- statement:
--   Every endpoint of the four actual bricks of a fixed-aperture bent track either belongs to the prescribed native cut set or is a mesh multiple inside its protected window. The endpoint planes of both the native and the far grid rooms satisfy the same window bounds.
-- source:
--   Lean project Theorems/RectangleTilingsNativeTrackCuts.lean, lines 165–291. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Native levels and mesh levels remain separated inside one exceptional chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open RectilinearNetworkSkeleton





















section
namespace ContinuousRectangleTilings.FixedApertureBentExit
end ContinuousRectangleTilings.FixedApertureBentExit
open ContinuousRectangleTilings
open ContinuousRectangleTilings.FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)

theorem ContinuousRectangleTilings.FixedApertureBentExit.trackPlane_classification (lo hi : Site 3) (fat : ℕ) (hg : fat ≤ pad)
    (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : let j := openCornerTurnAxis axis
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) + fat ≤ hi j) :
    (∀ (v : Fin 4) (k : Fin 3),
      let B := X.native.trackBox X.far (openCornerTurnAxis axis) v
      let a := openCornerAnchor F s
      let valid (p : ℤ) := pullPlane a s k p ∈ nativeCuts lo hi f L k ∨
        ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat k (pullPlane a s k p)
      valid (B.lower k) ∧ valid (B.upper k)) ∧
      ∀ (site : Site 3), site = X.native.site ∨ site = X.far → ∀ k,
        let a := openCornerAnchor F s
        let room := placedGridRoom T site
        nativeMeshWindow hi f L fat k (pullPlane a s k (room.lower k)) ∧
        nativeMeshWindow hi f L fat k (pullPlane a s k (room.upper k)) := by sorry
