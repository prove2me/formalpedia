-- Prove2me | Theorems.hex_8c.hex_2b.Thm_ContinuousRectangleTilings_FixedApertureBentExit_trackBoxes_eligible
-- name    : ContinuousRectangleTilings.FixedApertureBentExit.trackBoxes_eligible
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:40:50.49361+00:00
-- url     : https://prove2.me/theorems/8c2b39e6-6576-5c43-bc49-48d73b043e35
-- title:
--   Early wall eligibility of the literal padded track pieces
-- statement:
--   For a padded bent exit whose four literal track boxes lie in the protected enclosure, the theorem establishes early wall eligibility of each box using the stated pad, entrance and far-wall bounds.
-- source:
--   Lean project Theorems/RectangleTilingsNativeTrackWallReserve.lean, lines 30–117. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the actual early track endpoints against both literal outer walls. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.FixedApertureBentExit.trackBoxes_eligible
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hCut : reserve < cut)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : ∀ k : Fin 4, (X.native.trackBox X.far (openCornerTurnAxis axis) k).IsNestedIn R) :
    ∀ k : Fin 4, EarlyWallReserve.EligibleBox A (X.native.trackBox X.far (openCornerTurnAxis axis) k) reserve := by sorry
