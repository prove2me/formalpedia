-- Prove2me | solution 1 for Nonadditivity.Dilation.bell_output_law
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:14:17.063913+00:00
-- url     : https://prove2.me/submissions/732c17bd-bd6b-462d-91f9-312780016ea4

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a9.hex_db.Def_CapacityGap_DilationBell
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_b9.hex_2b.Thm_Nonadditivity_BellDecode_entry
import Theorems.hex_6e.hex_e4.Thm_Nonadditivity_BellDraw_expectation
import Theorems.hex_17.hex_95.Thm_Nonadditivity_BellReadout_displaced_bell_projector
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged

/-! The tensor product of the two actual flagged Kraus channels after regrouping its output. -/
noncomputable section
namespace Nonadditivity.BellTensor
open Finset Channels
open scoped Classical Matrix Kronecker

variable {d e F S K H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] [Fintype K] [Fintype H]



theorem joint_map (w : K → ℝ) (hw : ∀ k,0≤w k) (nw : ∑ k,w k=1)
    (v : H → ℝ) (hv : ∀ k,0≤v k) (nv : ∑ k,v k=1) (U : K → unitary (Matrix d d ℂ)) (V : H → unitary (Matrix e e ℂ))
    (f : K → F) (s : H → S) (X : Matrix (d×e) (d×e) ℂ) :
    let C := ((Flagged.channel w hw nw U f).tensor (Flagged.channel v hv nv V s)).reindex
      (Equiv.refl _) (Equiv.prodProdProdComm F d S e)
    let A := Flagged.channel (fun x : K×H => w x.1*v x.2) (fun x => mul_nonneg (hw _) (hv _))
      (by simp [Fintype.sum_prod_type,←Finset.mul_sum,nw,nv])
      (fun x => tensorUnitary (U x.1) (V x.2)) (fun x => (f x.1,s x.2))
    C.map X=A.map X := by
  intro C A
  apply (KrausChannel.map_eq_of_kraus_equiv C A (Equiv.refl _) _ X).symm
  intro x
  ext ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨k,l⟩ : 1
  change (Flagged.channel _ _ _ _ _).kraus x ((a,b),(i,j)) (k,l) =
      (Flagged.channel w hw nw U f).kraus x.1 (a,i) k * (Flagged.channel v hv nv V s).kraus x.2 (b,j) l
  rw [TensorFlags.flagged_kraus,TensorFlags.flagged_kraus,TensorFlags.flagged_kraus]
  simp only [Prod.mk.injEq,tensorUnitary,Matrix.kronecker_apply,Real.sqrt_mul (hw _),Complex.ofReal_mul]
  by_cases h1 : f x.1=a <;> by_cases h2 : s x.2=b <;> simp [h1,h2]
  ring

end Nonadditivity.BellTensor

end

/-! Joint Bell encoding for the mask and multiplier channels. Conditional on the
public mask and multipliers the Bell-label error is uniform on a product set. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h

private theorem sum_at_flags (b : M) (A : F) (f : M → G → F → R → ℂ) :
    (∑ k : (Fin m → Bool × ZMod p) × (F × R),
      if (Prod.fst ∘ k.1, k.2.1) = (b, A) then
        f (Prod.fst ∘ k.1) (Prod.snd ∘ k.1) k.2.1 k.2.2 else 0) =
      ∑ y, ∑ r, f b y A r := by
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => ZMod p)
  rw [Fintype.sum_prod_type, ← E.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ b', ∑ y, ∑ A', ∑ r, if (b', A') = (b, A) then f b' y A' r else 0) = _
  rw [sum_eq_single b]
  · apply sum_congr rfl
    intro y _
    rw [sum_eq_single A]
    · simp
    · intro A' _ hA; simp [hA]
    · simp
  · intro b' _ hb; simp [hb]
  · simp





private theorem grouped_entry (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) (X : Matrix (d × d) (d × d) ℂ)
    (b b' : M) (A A' : F) (i j : d × d) :
    ((Nonadditivity.Dilation.groupedPair l hl hl' hh U).map X) ((b, A), i) ((b', A'), j) =
      if (b, A) = (b', A') then (BellReadout.maskMass l b * prob F A : ℝ) *
        ∑ y : G, ∑ r : R, (((p : ℝ)^m)⁻¹ * ((h : ℝ)^m)⁻¹ : ℝ) *
        (let V : Matrix (d × d) (d × d) ℂ := Nonadditivity.Dilation.jointDisplacement U b A y r
         (V * X * Vᴴ) i j) else 0 := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  unfold Nonadditivity.Dilation.groupedPair Flagged.maskChannel Flagged.independentChannel partner pairChannel
  rw [joint_map, Flagged.channel_entry]
  split_ifs
  · let f (b : M) (y : G) (A : F) (r : R) : ℂ :=
      ((∏ t, (if b t then l else 1-l) / (p : ℝ)) * prob (F × R) (A, r) : ℝ) *
        (let V : Matrix (d × d) (d × d) ℂ := Nonadditivity.Dilation.jointDisplacement U b A y r
         (V * X * Vᴴ) i j)
    change (∑ k : (Fin m → Bool × ZMod p) × (F × R),
      if (Prod.fst ∘ k.1, k.2.1) = (b, A) then
        f (Prod.fst ∘ k.1) (Prod.snd ∘ k.1) k.2.1 k.2.2 else 0) = _
    rw [sum_at_flags, Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    dsimp only [f]
    rw [← mul_assoc]
    congr 1
    push_cast
    simp [BellReadout.maskMass, prob, Fintype.card_prod, Finset.prod_mul_distrib, div_eq_mul_inv]
    ring
  · rfl













end Nonadditivity.Dilation

end

/-! Joint Bell encoding for the mask and multiplier channels. Conditional on the
public mask and multipliers the Bell-label error is uniform on a product set. -/


open Nonadditivity
open Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h

theorem solution (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (a : G) :
    let D : unitary (Matrix ((M × F) × G) ((M × F) × G) ℂ) := BellDecode.basis W orth e
    ((readoutChannel l hl hl' hh U e).output (input W orth a)).matrix =
      (D : Matrix _ _ ℂ) * Matrix.diagonal (fun x => (readoutLaw hhp l a x : ℂ)) *
        (star D : Matrix _ _ ℂ) := by
  dsimp only
  let S := Nonadditivity.Dilation.groupedPair l hl hl' hh U
  let f := (Equiv.refl (M × F)).prodCongr e
  let T := S.reindex (Equiv.refl _) f
  change (T.output (input W orth a)).matrix = _
  have reindex : (T.output (input W orth a)).matrix =
      Matrix.reindex f f ((S.output (input W orth a)).matrix) :=
    KrausChannel.reindex_map S (Equiv.refl _) f _
  rw [reindex]
  ext ⟨⟨b, A⟩, x⟩ ⟨⟨b', A'⟩, y⟩ : 1
  rw [BellDecode.entry]
  change ((Nonadditivity.Dilation.groupedPair l hl hl' hh U).map (projector W a)) ((b,A),e.symm x) ((b',A'),e.symm y) = _
  rw [grouped_entry]
  split_ifs
  · let P (w : G) := projector W w (e.symm x) (e.symm y)
    have shift (z : G) (r : R) :
        let V : Matrix (d × d) (d × d) ℂ := Nonadditivity.Dilation.jointDisplacement U b A z r
        V * projector W a * Vᴴ = projector W (a + MaskAction.erase b z - word A r) := by
      have law := BellReadout.displaced_bell_projector W phase mul adj unit a
        (MaskAction.erase b z) (word A r) (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ)
      dsimp only at law
      simpa only [projector, amplitude, Nonadditivity.Dilation.jointDisplacement, tensorUnitary, BellOutput.conjugateUnitary,
        hW] using law
    simp_rw [shift]
    have law := BellDraw.expectation hh b (fun i => symbols hhp (A i))
      (fun i => symbolEquiv hhp (A i)) a P
    change ((BellReadout.maskMass l b * prob F A : ℝ) : ℂ) * (∑ z : G, ∑ r : R,
        (((p : ℝ)^m)⁻¹ * ((h : ℝ)^m)⁻¹ : ℝ) *
          P (a + MaskAction.erase b z - BellDraw.draw (fun i => symbolEquiv hhp (A i)) r)) = _
    rw [law, Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [readoutLaw, Complex.ofReal_mul]
    ring_nf
    rfl
  · rfl
