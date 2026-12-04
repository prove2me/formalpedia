-- Prove2me | Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
-- name    : RectangleTilingsCohortCutGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:22.068843+00:00
-- url     : https://prove2.me/theorems/abcc334b-bd72-5546-8d96-8f2a4e6dc152
-- title:
--   RectangleTilingsCohortCutGeometry

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Geometry and charge of boxes on the common compressed cut chart. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

section

variable {d : ℕ} {S : Fin d → Finset ℤ} {M : ℕ+} {keep : ℕ}
  (C : ∀ i, FiniteCutCompression (S i) M keep)

def compressCutBox (B : HalfOpenLatticeBox d) : HalfOpenLatticeBox d :=
  ⟨fun i => (C i).compressed (B.lower i), fun i => (C i).compressed (B.upper i)⟩

def UsesCuts (S : Fin d → Finset ℤ) (B : HalfOpenLatticeBox d) : Prop :=
  ∀ i, B.lower i ∈ S i ∧ B.upper i ∈ S i

theorem stretched_compressCutBox (B : HalfOpenLatticeBox d) (hB : UsesCuts S B) :
    stretchedLatticeBox (fun i => (C i).stretch) (compressCutBox C B) = B := by
  apply HalfOpenLatticeBox.ext
  · exact funext fun i => (C i).recovers _ (hB i).1
  · exact funext fun i => (C i).recovers _ (hB i).2

theorem compressCutBox_ordered {B : HalfOpenLatticeBox d} (hB : UsesCuts S B)
    (hOrdered : ∀ i, B.lower i ≤ B.upper i) :
    ∀ i, (compressCutBox C B).lower i ≤ (compressCutBox C B).upper i :=
  fun i => ((C i).compressed_le_iff (hB i).1 (hB i).2).mpr (hOrdered i)

theorem compressCutBox_nested {A B : HalfOpenLatticeBox d} (hA : UsesCuts S A) (hB : UsesCuts S B)
    (hn : A.IsNestedIn B) : (compressCutBox C A).IsNestedIn (compressCutBox C B) :=
  fun i => ⟨((C i).compressed_le_iff (hB i).1 (hA i).1).mpr (hn i).1,
    ((C i).compressed_le_iff (hA i).1 (hA i).2).mpr (hn i).2.1,
    ((C i).compressed_le_iff (hA i).2 (hB i).2).mpr (hn i).2.2⟩

theorem compressCutBox_width_ge {B : HalfOpenLatticeBox d} (hB : UsesCuts S B)
    (g : ℤ) (hg : 0 ≤ g) (hkeep : g ≤ keep) (i : Fin d) (hWidth : g ≤ B.upper i - B.lower i) :
    g ≤ (compressCutBox C B).upper i - (compressCutBox C B).lower i := by
  have h := (C i).distances _ (hB i).1 _ (hB i).2 (by omega)
  exact (le_min hkeep hWidth).trans h.1

theorem compressCutBox_width_eq_of_le {B : HalfOpenLatticeBox d} (hB : UsesCuts S B)
    (i : Fin d) (hOrdered : B.lower i ≤ B.upper i) (hKeep : B.upper i - B.lower i ≤ keep) :
    (compressCutBox C B).upper i - (compressCutBox C B).lower i = B.upper i - B.lower i := by
  have h := (C i).distances _ (hB i).1 _ (hB i).2 hOrdered
  rw [min_eq_right hKeep] at h
  exact le_antisymm h.2 h.1

theorem compressCutBox_separated {A B : HalfOpenLatticeBox d} (hA : UsesCuts S A) (hB : UsesCuts S B)
    {g : ℤ} (hg : 0 ≤ g) (hkeep : g ≤ keep) (h : A.SeparatedBy B g) :
    (compressCutBox C A).SeparatedBy (compressCutBox C B) g := by
  obtain ⟨i, hi | hi⟩ := h
  · have hd := (C i).distances _ (hA i).2 _ (hB i).1 (by omega)
    have hm : g ≤ min (keep : ℤ) (B.lower i - A.upper i) := le_min hkeep (by omega)
    refine ⟨i, Or.inl ?_⟩
    change (C i).compressed (A.upper i) + g ≤ (C i).compressed (B.lower i)
    omega
  · have hd := (C i).distances _ (hB i).2 _ (hA i).1 (by omega)
    have hm : g ≤ min (keep : ℤ) (A.lower i - B.upper i) := le_min hkeep (by omega)
    refine ⟨i, Or.inr ?_⟩
    change (C i).compressed (B.upper i) + g ≤ (C i).compressed (A.lower i)
    omega

end

section Three

variable {S : Fin 3 → Finset ℤ} {M : ℕ+} {keep : ℕ}
  (C : ∀ i, FiniteCutCompression (S i) M keep)

theorem compressCutBox_fatFace {A B : HalfOpenLatticeBox 3} (hA : UsesCuts S A) (hB : UsesCuts S B)
    {g : ℤ} (hg : 0 ≤ g) (hkeep : g ≤ keep) (hFace : FatRectangularFaceAdjacent g A B) :
    FatRectangularFaceAdjacent g (compressCutBox C A) (compressCutBox C B) := by
  obtain ⟨i, hCut, h⟩ := hFace
  refine ⟨i, hCut.imp (congrArg (C i).compressed) (congrArg (C i).compressed), ?_⟩
  intro j hj
  let lo := max (A.lower j) (B.lower j)
  let hi := min (A.upper j) (B.upper j)
  have hFat : g ≤ hi - lo := h j hj
  have hL : lo ∈ S j := by
    by_cases he : A.lower j ≤ B.lower j
    · simpa only [lo, max_eq_right he] using (hB j).1
    · simpa only [lo, max_eq_left (le_of_not_ge he)] using (hA j).1
  have hH : hi ∈ S j := by
    by_cases he : A.upper j ≤ B.upper j
    · simpa only [hi, min_eq_left he] using (hA j).2
    · simpa only [hi, min_eq_right (le_of_not_ge he)] using (hB j).2
  have hLo : (C j).compressed lo =
      max ((compressCutBox C A).lower j) ((compressCutBox C B).lower j) := by
    by_cases he : A.lower j ≤ B.lower j
    · have hs := ((C j).compressed_le_iff (hA j).1 (hB j).1).mpr he
      simp only [lo, max_eq_right he, compressCutBox, max_eq_right hs]
    · have he' := le_of_not_ge he
      have hs := ((C j).compressed_le_iff (hB j).1 (hA j).1).mpr he'
      simp only [lo, max_eq_left he', compressCutBox, max_eq_left hs]
  have hHi : (C j).compressed hi =
      min ((compressCutBox C A).upper j) ((compressCutBox C B).upper j) := by
    by_cases he : A.upper j ≤ B.upper j
    · have hs := ((C j).compressed_le_iff (hA j).2 (hB j).2).mpr he
      simp only [hi, min_eq_left he, compressCutBox, min_eq_left hs]
    · have he' := le_of_not_ge he
      have hs := ((C j).compressed_le_iff (hB j).2 (hA j).2).mpr he'
      simp only [hi, min_eq_right he', compressCutBox, min_eq_right hs]
  have ht := (C j).distances lo hL hi hH (by omega)
  rw [← hLo, ← hHi]
  exact (le_min hkeep hFat).trans ht.1

theorem finiteRegionCharge_compressCutBox_eq {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    (hM : ∀ R ∈ Q, ∀ i, (R i : ℕ) ∣ (M : ℕ)) {B : HalfOpenLatticeBox 3} (hB : UsesCuts S B)
    (hOrd : ∀ i, B.lower i ≤ B.upper i) :
    finiteRegionCharge Q (compressCutBox C B).finsetCells = finiteRegionCharge Q B.finsetCells := by
  let N := compressCutBox C B
  have hOrdN := compressCutBox_ordered C hB hOrd
  have hAnchor (i : Fin 3) : Int.ModEq (M : ℤ) (N.lower i) (B.lower i) :=
    (C i).compressed_phase (hB i).1
  have hSide (i : Fin 3) : Nat.ModEq (M : ℕ) (latticeBoxSideLengths N i) (latticeBoxSideLengths B i) := by
    apply Int.natCast_modEq_iff.mp
    have h₁ : ((latticeBoxSideLengths N i : ℕ) : ℤ) = N.upper i - N.lower i :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hOrdN i))
    have h₂ : ((latticeBoxSideLengths B i : ℕ) : ℤ) = B.upper i - B.lower i :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hOrd i))
    rw [h₁, h₂]
    exact ((C i).compressed_phase (hB i).2).sub ((C i).compressed_phase (hB i).1)
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three M hM N.lower B.lower
    (latticeBoxSideLengths N) (latticeBoxSideLengths B) hAnchor hSide
  rw [runGeometryBox_sideLengths_eq N hOrdN, runGeometryBox_sideLengths_eq B hOrd] at h
  exact h

end Three

end ContinuousRectangleTilings


