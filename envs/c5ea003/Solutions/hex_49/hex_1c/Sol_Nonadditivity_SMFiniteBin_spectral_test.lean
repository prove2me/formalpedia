-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.spectral_test
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:26.448048+00:00
-- url     : https://prove2.me/submissions/0597206e-3a0b-4992-b20f-e7b06838bfda

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_c8.hex_50.Thm_Nonadditivity_Affinity_binned_local_test
import Theorems.hex_3e.hex_0a.Thm_Nonadditivity_Affinity_disagreement_eq
import Theorems.hex_b8.hex_c9.Thm_Nonadditivity_Affinity_kernel_orthogonality_of_le
import Theorems.hex_78.hex_3c.Thm_Nonadditivity_SMFiniteBin_binned_acceptance_sq
import Theorems.hex_18.hex_89.Thm_Nonadditivity_SMFiniteBin_exists_bin_offset

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]




















theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h












































end Nonadditivity.Affinity

end

/-! A finite grid offset gives a physical spectral test from the mean mismatch
of the two log eigenvalues. -/
noncomputable section
namespace Nonadditivity.FineWindow
open Affinity Channels Entropy
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Every constructed test belongs to the double commutant of the two input
densities: it commutes with every symmetry shared by both physical states. -/
theorem binned_commutes {L : Type*} [Fintype L] [DecidableEq L] (a b : DensityMatrix d)
    (τ υ : ℝ → Option L) (X : Mat d) (ha : Commute a.matrix X) (hb : Commute b.matrix X) :
    Commute (binnedEffect a b τ υ) X := by
  have hh (c : DensityMatrix d) (v : ℝ → Option L) (l : L) (h : Commute c.matrix X) :
      Commute (window c v l) X := by
    rw [show window c v l = cfc (fun x : ℝ => if v x = some l then (1:ℝ) else 0) c.matrix by
      rw [c.positive.isHermitian.cfc_eq]; rfl]
    exact h.cfc_real _
  apply Commute.sum_left
  intro l _
  exact ((hh b υ l hb).mul_left (hh a τ l ha)).mul_left (hh b υ l hb)











end Nonadditivity.FineWindow

end

/-! Randomly shifted unit intervals for a finite family of spectral pairs. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

open MeasureTheory Set



theorem binIndex_endpoints {u : ℝ} (hu : u ∈ Set.Ioc 0 1) (x : ℝ) :
    (binIndex u x : ℝ) - 1 + u ≤ x ∧ x ≤ (binIndex u x : ℝ) + u := by
  have hx := Int.floor_add_fract x
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  have ⟨hu₀, hu₁⟩ := hu
  unfold binIndex
  split_ifs <;> push_cast <;> constructor <;> linarith


















end Nonadditivity.SMFiniteBin

end

/-! Finite single-coordinate tests on the original mask, in bits. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem pairMass_nonneg (a b : DensityMatrix d) (r : d × d) : 0 ≤ pairMass a b r :=
  mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)

private theorem pairMass_total (a b : DensityMatrix d) : ∑ r, pairMass a b r = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]













end Nonadditivity.SMFiniteBin

end

/-! Finite single-coordinate tests on the original mask, in bits. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {J : Type*} [Fintype J] (T : KrausChannel d d J) (a : DensityMatrix d)
    {K ω D : ℝ} (hK : 0 < K) (hω : 0 < ω)
    (hfix : ∀ z, Commute (T.output a).matrix (T.kraus z)) (dom : a.matrix ≤ D • (T.output a).matrix) :
    let b := T.output a
    ∃ L : Mat d, 0 ≤ L ∧ L ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      T.map L ≤ K⁻¹ • (1 : Mat d) ∧
      (∀ X : Mat d, Commute a.matrix X → Commute b.matrix X → Commute L X) ∧
      (2:ℝ)^(-ω) * (matchProb a b K ω)^2 ≤ (a.matrix*L).trace.re := by
  classical
  let b := T.output a
  let width := ω * Real.log 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp : 0 < width := mul_pos hω hlog
  let coord (s x : ℝ) := (Real.log x-Real.log s)/width
  let μ := pairMass a b
  obtain ⟨u, hu, cuts⟩ := exists_bin_offset μ
    (fun r => coord K (a.weights r.1)) (fun r => coord 1 (b.weights r.2)) (pairMass_nonneg a b)
  let key (s x : ℝ) := binIndex u (coord s x)
  let labels := Finset.univ.image (fun i => key K (a.weights i)) ∪
    Finset.univ.image (fun j => key 1 (b.weights j))
  have left (i : d) : key K (a.weights i) ∈ labels :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have right (j : d) : key 1 (b.weights j) ∈ labels :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let tag (s x : ℝ) : Option {l // l ∈ labels} :=
    if 0 < x then if h : key s x ∈ labels then some ⟨_, h⟩ else none else none
  let z (l : {l // l ∈ labels}) := Real.exp (width*((l.val:ℝ)-1+u))
  have endpoint (s x : ℝ) (hs : 0 < s) (hx : 0 < x) :
      s*Real.exp (width*((key s x : ℝ)-1+u)) ≤ x ∧
      x ≤ s*(Real.exp width*Real.exp (width*((key s x : ℝ)-1+u))) := by
    have ends := binIndex_endpoints hu (coord s x)
    have id : width * coord s x = Real.log (x/s) := by
      dsimp only [coord]
      rw [Real.log_div hx.ne' hs.ne']
      field_simp
    have he : s*Real.exp (width*coord s x) = x := by rw [id, Real.exp_log (div_pos hx hs), mul_div_cancel₀ _ hs.ne']
    constructor
    · calc _ ≤ s*Real.exp (width*coord s x) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ends.1 hp.le)) hs.le
           _ = x := he
    · calc x = s*Real.exp (width*coord s x) := he.symm
           _ ≤ s*Real.exp (width*((key s x:ℝ)+u)) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ends.2 hp.le)) hs.le
           _ = _ := by rw [←Real.exp_add]; congr 2; ring
  have cover (i : d) : tag K (a.weights i) = none → a.weights i = 0 := by
    intro h
    by_contra hn
    have pos := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hn)
    simp [tag, pos, left] at h
  have lower (l) (i : d) (hl : tag K (a.weights i) = some l) : K*z l ≤ a.weights i := by
    by_cases pos : 0 < a.weights i
    · simp only [tag, if_pos pos, dif_pos (left i),Option.some.injEq] at hl
      subst l
      exact (endpoint _ _ hK pos).1
    · simp [tag, pos] at hl
  have upper (l) (j : d) (hl : tag 1 (b.weights j) = some l) : b.weights j ≤ Real.exp width*z l := by
    by_cases pos : 0 < b.weights j
    · simp only [tag, if_pos pos, dif_pos (right j),Option.some.injEq] at hl
      subst l
      simpa only [one_mul] using (endpoint 1 _ zero_lt_one pos).2
    · simp [tag, pos] at hl
  let P := binnedEffect a b (tag K) (tag 1)
  let scale := (2:ℝ)^(-ω)
  have scalePos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have scaleId : scale * Real.exp width = 1 := by
    rw [show scale = Real.exp (Real.log 2 * -ω) by exact Real.rpow_def_of_pos (by norm_num) _,
      ← Real.exp_add, show Real.log 2 * -ω + width = 0 by dsimp [width]; ring, Real.exp_zero]
  have facts := binned_local_test T a (tag K) (tag 1) z K width hK (fun _ => Real.exp_pos _) cover hfix lower upper
  have pack : T.map (scale • P) ≤ K⁻¹ • (1 : Mat d) := by
    change T.linearMap (scale • P) ≤ _
    rw [T.linearMap.map_smul_of_tower]
    calc _ ≤ scale • ((K⁻¹*Real.exp width) • (1 : Mat d)) :=
           smul_le_smul_of_nonneg_left facts.2.2.2 scalePos.le
         _ = _ := by rw [smul_smul, mul_left_comm, scaleId, mul_one]
  refine ⟨scale • P, smul_nonneg scalePos.le facts.1,
    smul_le_smul_of_nonneg_left facts.2.1 scalePos.le, pack,
    fun X ha hb => (FineWindow.binned_commutes a b _ _ X ha hb).smul_left scale, ?_⟩
  have keyDiff (r : d × d) : |coord K (a.weights r.1)-coord 1 (b.weights r.2)| =
      |mismatch a b K r|/ω := by
    simp only [coord, mismatch, Real.log_one, sub_zero, ←sub_div, abs_div, abs_of_pos hp, abs_of_pos hlog]
    rw [div_div, show Real.log (a.weights r.1)-Real.log K-Real.log (b.weights r.2) =
        Real.log (a.weights r.1)-Real.log (b.weights r.2)-Real.log K by ring]
    dsimp only [width]
    rw [mul_comm ω]
  have dis (i j : d) : (if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j)) =
      μ (i,j) * (if key K (a.weights i) = key 1 (b.weights j) then 0 else 1) := by
    by_cases hi : a.weights i = 0
    · simp [μ, pairMass, hi]
    by_cases hj : b.weights j = 0
    · simp [μ, pairMass, kernel_orthogonality_of_le a b dom i j
        (lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)) hj]
    have ha := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)
    have hb := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hj)
    by_cases eq : key K (a.weights i) = key 1 (b.weights j) <;> simp [tag, ha, hb, left, right, eq]
  have fail := disagreement_eq a b (tag K) (tag 1) cover
  change 1-agreedMass a b (tag K) (tag 1) = ∑ i, ∑ j, if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j) at fail
  simp_rw [dis] at fail
  simp_rw [keyDiff] at cuts
  change (∑ r, μ r * (if key K (a.weights r.1) = key 1 (b.weights r.2) then 0 else 1)) ≤ _ at cuts
  rw [Fintype.sum_prod_type] at cuts
  have total := pairMass_total a b
  change ∑ r, μ r = 1 at total
  have dual (r : d × d) : max (1-|mismatch a b K r|/ω) 0 = 1-min (|mismatch a b K r|/ω) 1 := by
    rcases le_total (|mismatch a b K r|/ω) 1 with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
  have raw : matchProb a b K ω = 1-∑ r, μ r*min (|mismatch a b K r|/ω) 1 := by
    simp only [matchProb, dual, mul_sub, mul_one, Finset.sum_sub_distrib, μ, pairMass_total]
  have hm := (show 0 ≤ matchProb a b K ω from Finset.sum_nonneg fun r _ =>
    mul_nonneg (pairMass_nonneg _ _ r) (le_max_right ..))
  have gain : matchProb a b K ω ≤ agreedMass a b (tag K) (tag 1) := by linarith only [raw, cuts, fail]
  have hit := (pow_le_pow_left₀ hm gain 2).trans (binned_acceptance_sq a b (tag K) (tag 1))
  change scale * (matchProb a b K ω)^2 ≤ (a.matrix*(scale • P)).trace.re
  simpa only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_le_mul_of_nonneg_left hit scalePos.le
