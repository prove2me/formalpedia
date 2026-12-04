-- Prove2me | Definitions.hex_0f.hex_83.Def_RectangleTilingsChargeTranslationCatalogue
-- name    : RectangleTilingsChargeTranslationCatalogue
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:47.960285+00:00
-- url     : https://prove2.me/theorems/0f83eaf7-057a-5e21-9cde-995d7ef0a9e2
-- title:
--   RectangleTilingsChargeTranslationCatalogue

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
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators

/-!
# Finite translation-orbit catalogues for normalized actual run weights

The projected charge quotient has a common coordinate period. Closing a
finite alphabet under the finitely many residue-vector translations
therefore absorbs arbitrary anchor normalization and physical face phase
correction without reference to a coarse scale.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def chargeResidueVector (M : ℕ) (phase : Fin 3 → Fin M) : Site 3 := fun i => ((phase i).val : ℤ)

def chargeTranslationCatalogue (P : Finset (Box 3)) (M : ℕ) (W : Finset (RectangleChargeRing P)) :
    Finset (RectangleChargeRing P) :=
  (Finset.univ : Finset (Fin 3 → Fin M)).biUnion (fun phase => W.image (chargeShift P (chargeResidueVector M phase)))

theorem TwoAxisCondition.chargeShift_eq_of_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (g h : Site 3) (hgh : ∀ i, Int.ModEq (M : ℤ) (g i) (h i)) (c : RectangleChargeRing P) :
    chargeShift P g c = chargeShift P h c := by
  change faceChargeMonomial P g*c = faceChargeMonomial P h*c
  rw [hP.faceChargeMonomial_eq_of_modEq_three M hM g h hgh]

theorem TwoAxisCondition.chargeShift_mem_translationCatalogue {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing P)) (g : Site 3) {c : RectangleChargeRing P} (hc : c ∈ W) :
    chargeShift P g c ∈ chargeTranslationCatalogue P M W := by
  have hMp : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  let phase (i : Fin 3) : Fin M := ⟨(g i % (M : ℤ)).toNat, by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg (g i) hMp.ne')
    have hlt := Int.emod_lt_of_pos (g i) hMp
    rw [← he] at hlt
    exact_mod_cast hlt⟩
  have hmod (i : Fin 3) : Int.ModEq (M : ℤ) (g i) (chargeResidueVector M phase i) := by
    have he := Int.toNat_of_nonneg (Int.emod_nonneg (g i) hMp.ne')
    simpa only [phase, chargeResidueVector, he] using (Int.mod_modEq (g i) (M : ℤ)).symm
  apply Finset.mem_biUnion.mpr
  exact ⟨phase, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨c, hc, (hP.chargeShift_eq_of_modEq_three M hM g (chargeResidueVector M phase) hmod c).symm⟩⟩







def normalizedActualRunWeightCatalogue (P : Finset (Box 4)) (i : Fin 4) (M A : ℕ) :
    Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :=
  chargeTranslationCatalogue (ContinuousRectangleTilings.deleteAxisPalette P i) M (signedActualRunWeightCatalogue P i M A)

theorem projected_common_period {P : Finset (Box 4)} (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P i, ∀ j : Fin 3, (R j : ℕ) ∣ M := by
  intro R hR j
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
  exact hM S hS (i.succAbove j)

theorem TwoAxisCondition.normalized_actual_run_weight_mem_catalogue {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (M A : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) (anchor : Site 4)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i))
    (hc : c ∈ actualRunWeightCatalogue P i M (actualCoarseChartBound 4 (4+A))) (negative : Bool) :
    chargeShift (ContinuousRectangleTilings.deleteAxisPalette P i) (-Fin.removeNth i anchor) (signedRunTransfer negative c) ∈
      normalizedActualRunWeightCatalogue P i M A := by
  exact (hP.deleteAxisPalette i).chargeShift_mem_translationCatalogue M hMpos (projected_common_period i M hM)
    (signedActualRunWeightCatalogue P i M A) _ (signedRunTransfer_mem_catalogue P i M A c hc negative)





















end ContinuousRectangleTilings


