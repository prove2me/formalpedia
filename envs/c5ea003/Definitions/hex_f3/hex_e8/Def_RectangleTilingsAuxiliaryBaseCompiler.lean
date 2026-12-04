-- Prove2me | Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
-- name    : RectangleTilingsAuxiliaryBaseCompiler
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:32:20.833753+00:00
-- url     : https://prove2.me/theorems/f3e80b74-e4ff-5624-913a-01bc546ffc9a
-- title:
--   RectangleTilingsAuxiliaryBaseCompiler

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
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_af.hex_cd.Def_RectangleTilingsPreparedParticleReplacement
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors

/-!
# The auxiliary palette for upper base bands

Every auxiliary bar has one original-period side. The other two sides
are picked independently from two coprime lengths. Its charge ideal is
the original-period rod ideal, and every coordinate projection is positive
on sufficiently large rectangles.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def auxiliaryTransverseBox (c d : ℕ+) (choice : Fin 2 → Bool) : Box 2 :=
  fun j => if choice j then d else c

def auxiliaryBarBox (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool) : Box 3 :=
  Fin.insertNth (α := fun _ : Fin 3 => ℕ+) normal M (auxiliaryTransverseBox c d choice)

def auxiliaryTransversePalette (c d : ℕ+) : Finset (Box 2) :=
  Finset.univ.image (auxiliaryTransverseBox c d)

def auxiliaryBarPalette (M c d : ℕ+) : Finset (Box 3) :=
  (Finset.univ : Finset (Fin 3 × (Fin 2 → Bool))).image (fun u => auxiliaryBarBox M c d u.1 u.2)

@[simp] theorem auxiliaryBarBox_normal (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool) :
    auxiliaryBarBox M c d normal choice normal = M := by simp [auxiliaryBarBox]

@[simp] theorem auxiliaryBarBox_transverse (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool)
    (j : Fin 2) :
    auxiliaryBarBox M c d normal choice (normal.succAbove j) = auxiliaryTransverseBox c d choice j := by
  simp [auxiliaryBarBox]

theorem auxiliaryBarBox_mem (M c d : ℕ+) (normal : Fin 3) (choice : Fin 2 → Bool) :
    auxiliaryBarBox M c d normal choice ∈ auxiliaryBarPalette M c d :=
  Finset.mem_image.mpr ⟨(normal, choice), Finset.mem_univ _, rfl⟩



theorem auxiliaryBarPalette_card (M c d : ℕ+) (hMc : M ≠ c) (hMd : M ≠ d) (hcd : c ≠ d) :
    (auxiliaryBarPalette M c d).card = 12 := by
  unfold auxiliaryBarPalette
  have hinj : Function.Injective (fun u : Fin 3 × (Fin 2 → Bool) => auxiliaryBarBox M c d u.1 u.2) := by
    rintro ⟨i, b⟩ ⟨j, e⟩ h
    have hnormal : i = j := by
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      have hu := congrFun h i
      change auxiliaryBarBox M c d i b i = auxiliaryBarBox M c d j e i at hu
      rw [auxiliaryBarBox_normal, ← hk, auxiliaryBarBox_transverse] at hu
      cases hk' : e k
      · exact hMc (by simpa [auxiliaryTransverseBox, hk'] using hu)
      · exact hMd (by simpa [auxiliaryTransverseBox, hk'] using hu)
    subst j
    congr 1
    funext k
    have hu := congrFun h (i.succAbove k)
    change auxiliaryBarBox M c d i b (i.succAbove k) = auxiliaryBarBox M c d i e (i.succAbove k) at hu
    simp only [auxiliaryBarBox_transverse, auxiliaryTransverseBox] at hu
    cases hb : b k <;> cases he : e k <;> simp [hb, he, hcd, Ne.symm hcd] at hu ⊢
  rw [Finset.card_image_of_injective _ hinj]
  simp

private theorem auxiliary_pick_avoids_prime (c d : ℕ+) (hcd : Nat.Coprime c d) (p : ℕ)
    (hp : Nat.Prime p) : ∃ b : Bool, ¬ p ∣ ((if b then d else c : ℕ+) : ℕ) := by
  by_cases hc : p ∣ (c : ℕ)
  · refine ⟨true, ?_⟩
    simp only [if_true]
    intro hd
    have hg := Nat.dvd_gcd hc hd
    rw [hcd.gcd_eq_one] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  · exact ⟨false, by simpa using hc⟩

theorem auxiliaryTransversePalette_twoAxisCondition (c d : ℕ+) (hcd : Nat.Coprime c d) :
    TwoAxisCondition (auxiliaryTransversePalette c d) := by
  intro i j hij p q hp hq
  obtain ⟨b, hb⟩ := auxiliary_pick_avoids_prime c d hcd p hp
  obtain ⟨e, he⟩ := auxiliary_pick_avoids_prime c d hcd q hq
  let choice (k : Fin 2) := if k = i then b else e
  refine ⟨auxiliaryTransverseBox c d choice, Finset.mem_image.mpr ⟨choice, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
  · simpa [auxiliaryTransverseBox, choice] using hb
  · simpa [auxiliaryTransverseBox, choice, hij.symm] using he

theorem auxiliaryBarPalette_twoAxisCondition (M c d : ℕ+) (hcd : Nat.Coprime c d) :
    TwoAxisCondition (auxiliaryBarPalette M c d) := by
  intro i j hij p q hp hq
  have hx : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hik, hjk⟩ := hx i j hij
  obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hik
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hjk
  have hxy : x ≠ y := fun he => hij (congrArg k.succAbove he)
  obtain ⟨u, hu, hup, huq⟩ := auxiliaryTransversePalette_twoAxisCondition c d hcd x y hxy p q hp hq
  obtain ⟨choice, _, rfl⟩ := Finset.mem_image.mp hu
  exact ⟨auxiliaryBarBox M c d k choice, auxiliaryBarBox_mem M c d k choice,
    by simpa using hup, by simpa using huq⟩

/-- Every bar has a designated original-period side, with either
coprime length on each of its transverse axes. -/
theorem auxiliaryBarPalette_shape {M c d : ℕ+} {R : Box 3} (hR : R ∈ auxiliaryBarPalette M c d) :
    ∃ normal : Fin 3, R normal = M ∧ ∀ j ≠ normal, R j = c ∨ R j = d := by
  obtain ⟨⟨k, choice⟩, _, rfl⟩ := Finset.mem_image.mp hR
  refine ⟨k, auxiliaryBarBox_normal M c d k choice, ?_⟩
  intro j hj
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [auxiliaryBarBox_transverse]
  cases he : choice u <;> simp [auxiliaryTransverseBox, he]











theorem auxiliaryBar_commonPeriod (M c d : ℕ+) {R : Box 3} (hR : R ∈ auxiliaryBarPalette M c d)
    (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) * c * d := by
  obtain ⟨normal, hn, hOthers⟩ := auxiliaryBarPalette_shape hR
  by_cases hj : j = normal
  · subst j
    rw [hn]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  · rcases hOthers j hj with h | h
    · rw [h]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · rw [h]
      exact dvd_mul_left _ _

/-- The original period and both coprime side lengths are fixed
before the later geometric scale. An enlarged auxiliary common period
leaves uniformly positive reverse-update lengths. -/
theorem exists_auxiliaryBarScales (M : ℕ+) (minimum : ℕ) :
    ∃ c d period : ℕ+, Nat.Coprime c d ∧ (M : ℕ) < c ∧ (c : ℕ) < d ∧
      minimum ≤ c ∧ minimum ≤ d ∧ (auxiliaryBarPalette M c d).card = 12 ∧
      (M : ℕ) ∣ (period : ℕ) ∧
      ∀ R ∈ auxiliaryBarPalette M c d, ∀ j,
        (R j : ℕ) ∣ (period : ℕ) ∧ (R j : ℕ) + minimum + 1 ≤ (period : ℕ) := by
  let c : ℕ+ := ⟨max minimum ((M : ℕ) + 1), by have := le_max_right minimum ((M : ℕ) + 1); omega⟩
  let d : ℕ+ := ⟨(c : ℕ) + 1, by omega⟩
  let base : ℕ := (M : ℕ) * c * d
  have hBase : 0 < base := Nat.mul_pos (Nat.mul_pos M.pos c.pos) d.pos
  let period : ℕ+ := ⟨base * (minimum + 2), Nat.mul_pos hBase (by omega)⟩
  have hMc : (M : ℕ) < c := by
    change (M : ℕ) < max minimum ((M : ℕ) + 1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hcd : (c : ℕ) < d := Nat.lt_succ_self _
  have hSmall : minimum ≤ (c : ℕ) := le_max_left _ _
  have hDiv : base ∣ (period : ℕ) := dvd_mul_right _ _
  refine ⟨c, d, period, Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _), hMc, hcd,
    hSmall, hSmall.trans hcd.le, auxiliaryBarPalette_card M c d ?_ ?_ ?_, ?_, ?_⟩
  · exact fun he => hMc.ne (congrArg PNat.val he)
  · exact fun he => (hMc.trans hcd).ne (congrArg PNat.val he)
  · exact fun he => hcd.ne (congrArg PNat.val he)
  · exact ((dvd_mul_right (M : ℕ) (c : ℕ)).trans (dvd_mul_right _ (d : ℕ))).trans hDiv
  · intro R hR j
    have hd := auxiliaryBar_commonPeriod M c d hR j
    have hside := Nat.le_of_dvd hBase hd
    have hInc := Nat.mul_le_mul_right (minimum + 1) (show 1 ≤ base from hBase)
    rw [Nat.one_mul] at hInc
    refine ⟨hd.trans hDiv, ?_⟩
    change (R j : ℕ) + minimum + 1 ≤ base * (minimum + 2)
    rw [show minimum + 2 = (minimum + 1) + 1 by omega, Nat.mul_succ]
    omega

private theorem auxiliaryBar_axisFactor_zero (M c d : ℕ+) (hcd : Nat.Coprime c d) (i : Fin 3) :
    geometricFactor (chargeCoordinate (auxiliaryBarPalette M c d) i :
      RectangleChargeRing (auxiliaryBarPalette M c d)) (M : ℕ) = 0 := by
  let H := auxiliaryBarPalette M c d
  let A := RectangleChargeRing H
  let var (j : Fin 3) : A := chargeCoordinate H j
  let s := geometricFactor (var i) (M : ℕ)
  let g (R : Box 2) : A := geometricFactor (var (i.succAbove 0)) (R 0 : ℕ) *
    geometricFactor (var (i.succAbove 1)) (R 1 : ℕ)
  let generators : Set A := g '' (auxiliaryTransversePalette c d : Set (Box 2))
  have hJ : Ideal.span generators = ⊤ :=
    (auxiliaryTransversePalette_twoAxisCondition c d hcd).geometricFactorSpan_eq_top
      (show (0 : Fin 2) ≠ 1 by decide) (var (i.succAbove 0)) (var (i.succAbove 1))
  have hs : s ∈ (Ideal.span generators).annihilator := by
    apply (Submodule.mem_annihilator_span generators s).2
    rintro ⟨z, hz⟩
    obtain ⟨R, hR, rfl⟩ := hz
    obtain ⟨choice, _, rfl⟩ := Finset.mem_image.mp hR
    have hz := rectangleCharge_eq_zero_of_mem (auxiliaryBarBox_mem M c d i choice)
    rw [rectangleCharge_eq_prod, Fin.prod_univ_succAbove _ i, Fin.prod_univ_two] at hz
    change s * g (auxiliaryTransverseBox c d choice) = 0
    simpa only [s, g, var, H, auxiliaryBarBox_normal, auxiliaryBarBox_transverse] using hz
  rw [hJ] at hs
  have hh := (Submodule.mem_annihilator.mp hs) (1 : A) Submodule.mem_top
  simpa [s, var, H, smul_eq_mul] using hh

/-- The auxiliary palette imposes exactly the three original period
rod relations. This identifies its zero-charge regions with the
period-base zero-charge regions used by the network interface. -/
theorem auxiliaryBarPalette_chargeIdeal (M c d : ℕ+) (hcd : Nat.Coprime c d) :
    rectangleChargeIdeal (auxiliaryBarPalette M c d) = rectangleChargeIdeal (ProjectedArray.periodPalette M) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨R, hR, rfl⟩
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change rectangleCharge (ProjectedArray.periodPalette M) (fun j => (R j : ℕ)) = 0
    obtain ⟨normal, hn, _⟩ := auxiliaryBarPalette_shape hR
    rw [rectangleCharge_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ normal)
    rw [hn]
    exact ProjectedArray.geometricFactor_period_eq_zero M normal
  · apply Ideal.span_le.mpr
    rintro f ⟨R, hR, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change rectangleCharge (auxiliaryBarPalette M c d) (fun k => (axisBar j M k : ℕ)) = 0
    rw [rectangleCharge_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [axisBar_same]
    exact auxiliaryBar_axisFactor_zero M c d hcd j



/-- The geometric interface required by upper-band compilation. The
periodic support is literal, and every other direction is fat. -/
structure AuxiliaryPeriodicPrimitive (M minimum : ℕ) (B : HalfOpenLatticeBox 3) (normal : Fin 3) : Prop where
  supportPositive : B.lower normal < B.upper normal
  supportPeriod : (M : ℤ) ∣ B.upper normal - B.lower normal
  transverseFat : ∀ j ≠ normal, (minimum : ℤ) ≤ B.upper j - B.lower j







open TypedParticle ParticleBoundaryStages SparseDetours SparseDetourStages





/-- The bounded geometric output needed from an auxiliary positive
movie. It records whole primitives, including crossing carriers. -/
structure AuxiliaryBasePrimitiveCover (M minimum bound : ℕ) (V : Finset (Site 3)) where
  count : ℕ
  count_le : count ≤ bound
  box : Fin count → HalfOpenLatticeBox 3
  normal : Fin count → Fin 3
  geometry : ∀ k, AuxiliaryPeriodicPrimitive M minimum (box k) (normal k)
  disjoint : Pairwise (fun k l => Disjoint (box k).finsetCells (box l).finsetCells)
  cover : (Finset.univ : Finset (Fin count)).biUnion (fun k => (box k).finsetCells) = V



end ContinuousRectangleTilings


