-- Prove2me | Theorems.hex_e2.hex_af.Thm_ContinuousRectangleTilings_exists_uniform_auxiliaryCap_primitiveCover
-- name    : ContinuousRectangleTilings.exists_uniform_auxiliaryCap_primitiveCover
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:52:36.351599+00:00
-- url     : https://prove2.me/theorems/e2afb817-ace1-5105-a9c4-23976c5c1088
-- title:
--   Uniform auxiliary covers of punctured cap charts
-- statement:
--   A connected fat chart whose bounded and separated interior holes leave zero auxiliary-bar charge has an exact auxiliary primitive cover. The primitive count depends on the fixed aperture, the number of chart cells and holes, and the hole width bound, with no dependence on the full geometric size of the chart.
-- source:
--   Lean project Theorems/RectangleTilingsUniformAuxiliaryCap.lean, lines 106–270. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Routed compressed cap geometry and a uniform stretched primitive count. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators







section

variable {V ι : Type} [Fintype V] (B : V → HalfOpenLatticeBox 3)
  (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
  {M : ℕ+} {keep : ℕ} (C : ∀ i, FiniteCutCompression (cohortChartCuts B old H i) M keep)



end

theorem ContinuousRectangleTilings.exists_uniform_auxiliaryCap_primitiveCover (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ (N oldCount oldBound : ℕ),
      ∃ fat margin bound : ℕ, 0 < fat ∧ 0 < margin ∧
      ∀ {V ι : Type} [Fintype V]
        (B : V → HalfOpenLatticeBox 3) (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3),
        Fintype.card V ≤ N → (∀ v, (old v).card ≤ oldCount) →
        (Pairwise fun v w => Disjoint (B v).cells (B w).cells) →
        (∀ v j, (fat : ℤ) ≤ (B v).upper j - (B v).lower j) →
        (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
          (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
        (∀ v p, p ∈ old v → ∀ j, (B v).lower j + (margin : ℤ) ≤ (H v p).lower j ∧
          (H v p).upper j + (margin : ℤ) ≤ (B v).upper j) →
        (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (margin : ℤ)) →
        ∀ root : V, (∀ v, Relation.ReflTransGen (fun v w => FatRectangularFaceAdjacent fat (B v) (B w)) root v) →
        finiteRegionCharge (auxiliaryBarPalette M c d) (cohortPuncturedCells B old H) = 0 →
        Nonempty (AuxiliaryBasePrimitiveCover M width bound (cohortPuncturedCells B old H)) := by sorry
