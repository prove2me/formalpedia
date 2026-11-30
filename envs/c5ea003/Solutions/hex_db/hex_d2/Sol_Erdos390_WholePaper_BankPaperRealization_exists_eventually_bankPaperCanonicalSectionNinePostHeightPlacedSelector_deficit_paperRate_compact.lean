-- Prove2me | solution 1 for Erdos390.WholePaper.BankPaperRealization.exists_eventually_bankPaperCanonicalSectionNinePostHeightPlacedSelector_deficit_paperRate_compact
-- status  : ACCEPTED   (prove)
-- author  : @doctosil
-- created : 2026-09-17T17:29:50.562996+00:00
-- url     : https://prove2.me/submissions/ffa8aece-0db2-4389-9b89-79e8c1a0233c

import Definitions.hex_67.hex_5a.Def_erdos390_remaining_analytic_propositions_007
import Mathlib
import Definitions.hex_76.hex_96.Def_erdos390_source_bank_interface
import Definitions.hex_5d.hex_4e.Def_erdos390_dickman_step_function
import Theorems.hex_39.hex_e2.Thm_MediumPNT
import Definitions.hex_75.hex_e8.Def_erdos390_analytic_foundations_001
import Theorems.hex_b9.hex_e5.Thm_Erdos390_Full_DickmanBasic_kernel_product_bound
import Theorems.hex_ea.hex_3f.Thm_Erdos390_Full_DickmanBasic_rho_pos_on_zero_five
import Theorems.hex_ee.hex_53.Thm_Erdos390_Full_DickmanBasic_kernel_secondDerivative_first_bound
import Definitions.hex_3e.hex_11.Def_erdos390_analytic_foundations_002
import Definitions.hex_8a.hex_dc.Def_erdos390_analytic_foundations_003
import Definitions.hex_9b.hex_d3.Def_erdos390_analytic_foundations_004
import Definitions.hex_85.hex_b7.Def_erdos390_analytic_foundations_005
import Definitions.hex_c5.hex_90.Def_erdos390_analytic_foundations_006
import Definitions.hex_4d.hex_1c.Def_erdos390_analytic_foundations_007
import Definitions.hex_8c.hex_9a.Def_erdos390_analytic_foundations_008
import Definitions.hex_49.hex_ae.Def_erdos390_analytic_foundations_009
import Definitions.hex_e6.hex_2c.Def_erdos390_analytic_foundations_010
import Theorems.hex_4a.hex_b8.Thm_Erdos390_WholePaper_BankPaperRealization_abs_balanced_three_interval_cutoff_le_paperRate
import Theorems.hex_e2.hex_34.Thm_Erdos390_WholePaper_BankPaperRealization_abs_balanced_three_interval_sub_periodic_frozen_le
import Theorems.hex_eb.hex_e0.Thm_Erdos390_WholePaper_BankPaperRealization_abs_fourFiveActualReciprocalProductThree_sub_continuum_le
import Theorems.hex_52.hex_a1.Thm_Erdos390_WholePaper_BankPaperRealization_abs_roughCanonicalAggregateGuardResidual_le_majorant
import Theorems.hex_2f.hex_ab.Thm_Erdos390_WholePaper_BankPaperRealization_bankPaperCanonicalSignedResidualTargetLedger_of_chargeDvd
import Theorems.hex_5f.hex_96.Thm_Erdos390_WholePaper_BankPaperRealization_eventually_roughCanonicalBalancedRawSignedValuationResidualBound
import Theorems.hex_14.hex_51.Thm_Erdos390_WholePaper_BankPaperRealization_eventually_roughCanonicalSignedExceptionalResidualBound_of_coreChamber
import Theorems.hex_43.hex_5b.Thm_Erdos390_WholePaper_BankPaperRealization_eventually_roughCanonicalUniformGuardedPostchargeCorrectionDensityBound_compact
import Theorems.hex_64.hex_85.Thm_Erdos390_WholePaper_BankPaperRealization_eventually_roughCanonicalUniformRawRowCorrectionDensityBound_compact
import Theorems.hex_ec.hex_a0.Thm_Erdos390_WholePaper_BankPaperRealization_exists_uniform_sectionNinePostHeightPlacementValuationMoment_paperRate_compact
import Theorems.hex_0a.hex_22.Thm_Erdos390_WholePaper_BankPaperRealization_exists_uniform_topFrozenRoundedSmoothSourceToGuardedValuationDefectBound_paperRate_compact
import Theorems.hex_1e.hex_6b.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveContinuumOrderedMixtureMain_eq_mixtureIntegralMain_of_intervalIntegrable
import Theorems.hex_f9.hex_4d.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveLastPrimeRealPhysicalIntegral_eq_cutoffIntegral
import Theorems.hex_00.hex_2f.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveMovingSimplexHybridCellProductTwo_sub_iterated
import Theorems.hex_9c.hex_26.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveMovingSimplexIteratedRealCellProductThree_eq_activePhysical
import Theorems.hex_ae.hex_0e.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveMovingSimplexTwoIntegratedHybridThree_sub_iterated
import Theorems.hex_9c.hex_a8.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveRealEndpointFullyBoundedAssemblyError_le_logCube
import Theorems.hex_94.hex_fc.Thm_Erdos390_WholePaper_BankPaperRealization_fourFiveRightDiscreteBVNorm_cutoffSequence_le_two
import Theorems.hex_79.hex_86.Thm_Erdos390_WholePaper_BankPaperRealization_roughCanonicalFourFiveDeepBroadClippingExcess_le
import Theorems.hex_c4.hex_74.Thm_Erdos390_WholePaper_BankPaperRealization_roughCanonicalFourFiveDeepHighFrozenDisplacement_le
import Theorems.hex_c4.hex_79.Thm_Erdos390_WholePaper_BankPaperRealization_roughCanonicalFourFiveDeepUpperHigh_noClipping_of_scale
import Theorems.hex_99.hex_50.Thm_Erdos390_WholePaper_BankPaperRealization_roughCanonicalSignedExceptionalCutoffIntervalEstimate_of_geometry_or_empty
import Theorems.hex_b4.hex_99.Thm_Erdos390_WholePaper_BankPaperRealization_roughCanonicalSignedExceptionalDeepIntervalEstimate_of_inputs
import Theorems.hex_d6.hex_2a.Thm_Erdos390_WholePaper_BankPaperRealization_roughCoreDiscreteVariation_fourFiveFrozenKernelWeight_le





section
universe u_1
theorem Erdos390.WholePaper.BankPaperRealization.exists_uniform_topFrozenRoundedSmoothSourceToGuardedValuationDefectBound_paperRate : Erdos390.RemainingAnalyticGoal007_013.{u_1} := @Erdos390.WholePaper.BankPaperRealization.exists_uniform_topFrozenRoundedSmoothSourceToGuardedValuationDefectBound_paperRate_compact
end
section
universe u_1
theorem Erdos390.WholePaper.BankPaperRealization.exists_uniform_sectionNinePostHeightPlacementValuationMoment_paperRate : Erdos390.RemainingAnalyticGoal007_012.{u_1} := @Erdos390.WholePaper.BankPaperRealization.exists_uniform_sectionNinePostHeightPlacementValuationMoment_paperRate_compact
end
section
theorem Erdos390.WholePaper.BankPaperRealization.eventually_roughCanonicalUniformRawRowCorrectionDensityBound : Erdos390.RemainingAnalyticGoal004_018 := @Erdos390.WholePaper.BankPaperRealization.eventually_roughCanonicalUniformRawRowCorrectionDensityBound_compact
end
section
theorem Erdos390.WholePaper.BankPaperRealization.eventually_roughCanonicalUniformGuardedPostchargeCorrectionDensityBound : Erdos390.RemainingAnalyticGoal004_017 := @Erdos390.WholePaper.BankPaperRealization.eventually_roughCanonicalUniformGuardedPostchargeCorrectionDensityBound_compact
end
/- Source module: Erdos390.Full.HeadPattern -/
section


/-!
# Exact finite head patterns

The marked smooth cells impose exact valuations at finitely many fixed head
primes.  This file records their integral factor and modulus and proves the
factorization/divisibility part of the inclusion--exclusion reduction.  No
smooth-number asymptotic is used here.
-/

open scoped BigOperators
open scoped ArithmeticFunction.Moebius

namespace Erdos390.Full.HeadPattern



namespace Pattern

variable (P : Pattern)











theorem modulus_ne_zero : P.modulus ≠ 0 := by
  rw [modulus]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (P.prime_mem p hp).ne_zero























end Pattern

end Erdos390.Full.HeadPattern

end

/- Source module: Erdos390.Full.StructuredCells -/
section


/-!
# Exact structured-cell reductions

This file defines the actual finite smooth intervals and exact head cells.
It proves the finite inclusion--exclusion identity before any use of a
friable-number asymptotic.
-/

open scoped BigOperators ArithmeticFunction.Moebius

namespace Erdos390.Full.StructuredCells

open HeadPattern



























theorem modulus_mem_smoothNumbers (P : Pattern) {y : ℕ}
    (hhead : ∀ p ∈ P.primes, p ≤ y) :
    P.modulus ∈ Nat.smoothNumbers (y + 1) := by
  rw [Pattern.modulus]
  apply Finset.prod_induction (s := P.primes)
    (fun p ↦ p)
    (fun z ↦ z ∈ Nat.smoothNumbers (y + 1))
    (fun _ _ ha hb ↦ Nat.mul_mem_smoothNumbers ha hb)
    (by simp [Nat.mem_smoothNumbers])
  intro p hp
  exact Nat.mem_smoothNumbers_of_lt (P.prime_mem p hp).pos
    (Nat.lt_succ_of_le (hhead p hp))









end Erdos390.Full.StructuredCells

end

/- Source module: Erdos390.Full.FriableAsymptotic -/
section


/-!
# Friable counts on the Erdős 390 scale

This file develops the arithmetic side of the uniform Dickman estimate from
Mathlib's actual finite set `Nat.smoothNumbersUpTo`.  In particular, the
statements below are exact finite identities: no asymptotic count is exposed
as a hypothesis or a contract.

Our second parameter `y` is inclusive: `friableCount X y` counts positive
integers at most `X` all of whose prime factors are at most `y`.  Thus the
underlying Mathlib smoothness threshold is `y + 1`.
-/

open scoped BigOperators
open Filter Topology Asymptotics

namespace Erdos390.Full.FriableAsymptotic

open ArithmeticModel DickmanBasic Scale

/-! ## Quantitative prime-number input

The finite de Bruijn induction below needs a power-saving prime Stieltjes
estimate.  We derive it here from the audited medium-strength PNT, rather than
postulating a prime-distribution contract.  The exponential PNT remainder is
stronger than every fixed power of `1 / log x`.
-/



















































/-! ## Explicit regularity of the finite Dickman kernel -/









/-! ## The Dickman test weight in the prime recurrence -/



















































/-! ## Explicit oscillation and Riemann error for the Dickman weight -/


open DickmanBasic






























/-! ## Quantitative PNT transfer for the Dickman prime weight

The following estimates combine the preceding Chebyshev--Stieltjes identity,
the audited medium PNT, and the explicit Dickman-weight oscillation bound.
They are the one-prime analytic input for the finite de Bruijn induction.
-/


















/-! ## Uniform floor stability for the recursive Dickman kernel -/






















































/-- The integral cutoff `floor(n^(2/9))` retains enough logarithmic size
for the complete four-mark coordinate range. -/
theorem eventually_one_fifth_L_le_log_yNat :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 5 : ℝ) * L n ≤ Real.log (yNat n : ℝ) := by
  have hyTop : Filter.Tendsto (fun n : ℕ => y n)
      Filter.atTop Filter.atTop := by
    simpa [y] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp
        tendsto_natCast_atTop_atTop)
  have hLTop : Filter.Tendsto L Filter.atTop Filter.atTop := by
    simpa [L] using
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_gt_atTop 0,
    hyTop.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    hLTop.eventually
      (Filter.eventually_ge_atTop (45 * Real.log 2))] with n hn hyn hLn
  have hypos : 0 < y n := y_pos hn
  have hyNatLower : y n / 2 ≤ (yNat n : ℝ) := by
    have hfloor : y n < (yNat n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hyNatPos : (0 : ℝ) < (yNat n : ℝ) :=
    (div_pos hypos (by norm_num)).trans_le hyNatLower
  have hlogLower : Real.log (y n / 2) ≤ Real.log (yNat n : ℝ) :=
    Real.log_le_log (div_pos hypos (by norm_num)) hyNatLower
  have hlogDiv : Real.log (y n / 2) = Real.log (y n) - Real.log 2 := by
    rw [Real.log_div hypos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  calc
    (1 / 5 : ℝ) * L n ≤ Real.log (y n / 2) := by
      rw [hlogDiv, log_y hn]
      linarith
    _ ≤ Real.log (yNat n : ℝ) := hlogLower






end Erdos390.Full.FriableAsymptotic

end

/- Source module: Erdos390.Full.PaperScaleEndpoint -/
section


/-! Quantitative endpoint specialization at the paper scale. -/

namespace Erdos390.Full.PaperScaleMarkedCell









theorem log_y_sub_log_yNat_bounds {n : ℕ} (hn : 0 < n)
    (hy2 : 2 ≤ ArithmeticModel.y n) :
    0 ≤ Real.log (ArithmeticModel.y n) -
          Real.log (ArithmeticModel.yNat n : ℝ) ∧
      Real.log (ArithmeticModel.y n) -
          Real.log (ArithmeticModel.yNat n : ℝ) ≤ Real.log 2 := by
  have hypos : 0 < ArithmeticModel.y n := Scale.y_pos hn
  have hyNatUpper : (ArithmeticModel.yNat n : ℝ) ≤ ArithmeticModel.y n :=
    Nat.floor_le hypos.le
  have hyNatLower : ArithmeticModel.y n / 2 ≤
      (ArithmeticModel.yNat n : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (ArithmeticModel.y n)
    change ArithmeticModel.y n <
      (ArithmeticModel.yNat n : ℝ) + 1 at hfloor
    linarith
  have hyNatPos : (0 : ℝ) < (ArithmeticModel.yNat n : ℝ) :=
    (div_pos hypos (by norm_num)).trans_le hyNatLower
  have hlogUpper : Real.log (ArithmeticModel.yNat n : ℝ) ≤
      Real.log (ArithmeticModel.y n) :=
    Real.log_le_log hyNatPos hyNatUpper
  have hlogLower : Real.log (ArithmeticModel.y n / 2) ≤
      Real.log (ArithmeticModel.yNat n : ℝ) :=
    Real.log_le_log (div_pos hypos (by norm_num)) hyNatLower
  have hlogDiv : Real.log (ArithmeticModel.y n / 2) =
      Real.log (ArithmeticModel.y n) - Real.log 2 := by
    rw [Real.log_div hypos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hlogDiv] at hlogLower
  constructor <;> linarith















end Erdos390.Full.PaperScaleMarkedCell

end

/- Source module: Erdos390.Full.PaperBridgeFit -/
section


/-!
# The finite arithmetic data in the bridge fit

This file instantiates the nonlinear finite-family layer with the actual
objects appearing in Lemmas 8.5--8.6 and Proposition 8.7: guarded smooth
structured cells, arithmetic prime bands, valuation statistics, the physical
logarithm, centered head indicators, and the compensated slow score.

The sample is the tagged disjoint union of the paper's cells.  Tagging is the
formal counterpart of the disjointification performed before normalization;
the underlying integer remains available as `Sample.value`.

All statements in this file are finite identities.  Asymptotic marked-smooth
estimates are not silently inserted as hypotheses equivalent to the desired
fit.  Where a later analytic estimate is still needed, the exact finite
quantity it must bound is exposed explicitly.
-/

open scoped BigOperators
open Metric Set

namespace Erdos390.Full

noncomputable section

open ArithmeticModel StructuredCells HeadPattern

namespace PaperBridgeFit







namespace StructuredSampleData

variable {Head : Type*} [Fintype Head]





























/-- Every integer in the guarded sample is smooth at the paper's integral
cutoff.  Guard deletion changes neither smoothness nor the head pattern. -/
theorem value_mem_smoothNumbers (D : StructuredSampleData Head) (m : D.Sample) :
    D.value m ∈ Nat.smoothNumbers (yNat D.n + 1) := by
  have hm : D.value m ∈ structuredCell
      (D.pattern (D.cellOf m).1) (D.lo (D.cellOf m).2)
      (D.hi (D.cellOf m).2) (yNat D.n) :=
    (Finset.mem_sdiff.mp (D.value_mem_cell m)).1
  exact (mem_smoothInterval.mp (mem_structuredCell.mp hm).1).2.2





end StructuredSampleData



namespace BaselineAllocation

variable {Head : Type*} [Fintype Head]
  {D : StructuredSampleData Head}



















end BaselineAllocation









namespace BridgeData

variable {Head Band : Type*} [Fintype Head] [DecidableEq Head]
  [Fintype Band] [DecidableEq Band]
  (B : BridgeData Head Band)

















































































/-! ### Exact main/nuisance coordinate splitting -/

































































































































/-! ## Exact target and moment correspondence -/















































































/-! ## Actual baseline mixture and coarse cells -/





























































































/-! ## Explicit finite diameter -/





















/-! ## A finite `ell^1` tilt bound -/













































/-! ## Target envelopes imply the ODE radius margin -/















/-! ## Concrete Proposition 8.7 endpoint -/











end BridgeData

/-! ## Non-circular order of asymptotic choices -/



end PaperBridgeFit

end


end Erdos390.Full

end

/- Source module: Erdos390.Full.PrimeBandQuadrature -/
section


/-!
# Audited harmonic prime quadrature on moving positive cells

The continuum transfer in Lemma 8.4 uses prime cells whose endpoints are
powers of the smoothness scale.  This file starts the required arithmetic
quadrature from the actual Chebyshev function.  The key identity below has no
Mertens constant: it subtracts Abel summation at two endpoints and isolates
the quantitative PNT remainder exactly.
-/

open scoped BigOperators
open Set
open Filter Topology Asymptotics

noncomputable section

namespace Erdos390.Full.PrimeBandQuadrature

open MeasureTheory
open Erdos390.Full.PrimeSums
open Erdos390.Full.FriableAsymptotic



























/-! ## The first logarithmic moment -/















/-! ## Quantitative PNT remainder -/





















/-! ## Exact alignment with the paper's logarithmic coordinate -/





















theorem fullReciprocalSumUniformConstant_pos :
    0 < fullReciprocalSumUniformConstant :=
  (Classical.choose_spec
    exists_fullReciprocalSum_interval_error_bound).1



theorem fullReciprocalSumUniform_bound
    (A Y : ℕ) (hA : fullReciprocalSumUniformCutoff ≤ A)
    (hAY : A ≤ Y) :
    |fullReciprocalSum Y - fullReciprocalSum A -
        (Real.log (Real.log (Y : ℝ)) -
          Real.log (Real.log (A : ℝ)))| ≤
      5 * fullReciprocalSumUniformConstant / Real.log (A : ℝ) ^ 3 :=
  (Classical.choose_spec
    (Classical.choose_spec
      exists_fullReciprocalSum_interval_error_bound).2) A Y hA hAY



end Erdos390.Full.PrimeBandQuadrature

end

/- Source module: Erdos390.Full.PaperPrimePowerTailRate -/
section


/-!
# The elementary `p L / yNat^4` tail rate

The valuation cutoff used in the nuisance estimates is `T = yNat n ^ 4`.
For every active prime `p <= yNat n`, its omitted tail becomes negligible
on the sharp `1 / (p L)` scale because `p L / T -> 0` uniformly in `p`.
-/

open Filter Topology

namespace Erdos390.Full.PaperPrimePowerTailRate

open ArithmeticModel Scale

noncomputable section



/-- The integral smoothness cutoff is eventually at least `n^(1/5)`.
This deliberately uses only the already-proved logarithmic lower bound for
`yNat`; no informal floor comparison is hidden. -/
theorem eventually_rpow_one_fifth_le_yNat :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 5 : ℝ) ≤ (yNat n : ℝ) := by
  filter_upwards [FriableAsymptotic.eventually_one_fifth_L_le_log_yNat,
    Filter.eventually_gt_atTop 1] with n hlog hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hL : 0 < L n := L_pos hn
  have hlogYpos : 0 < Real.log (yNat n : ℝ) := by
    exact (by positivity : 0 < (1 / 5 : ℝ) * L n).trans_le hlog
  have hYpos : (0 : ℝ) < (yNat n : ℝ) :=
    (Real.log_pos_iff (Nat.cast_nonneg _)).mp hlogYpos |>.trans' zero_lt_one
  calc
    (n : ℝ) ^ (1 / 5 : ℝ) =
        Real.exp ((1 / 5 : ℝ) * L n) := by
      rw [Real.rpow_def_of_pos hnpos]
      congr 1
      unfold L
      ring
    _ ≤ Real.exp (Real.log (yNat n : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = (yNat n : ℝ) := Real.exp_log hYpos





end

end Erdos390.Full.PaperPrimePowerTailRate

end

/- Source module: Erdos390.WholePaper.CompleteRoughRowPartition -/
section


/-!
# The finite partition into complete rough rows

For a finite set `A`, its complete rough labels are precisely the labels
actually attained on `A`.  Filtering `A` at one such label gives the
corresponding row.  These rows form a literal finite partition of `A`:
they are nonempty, lie in `A`, have constant complete signature, are
pairwise disjoint, and have union exactly `A`.

The final results transport arbitrary additive weights across this
partition, including the factorization-coordinate weights used later in
the paper.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

noncomputable section

/-! ## Labels and row fibers -/









/-- A label is attained on `A` exactly when its row fiber is nonempty. -/
theorem mem_completeRoughLabelSet_iff_rowFiber_nonempty
    {y label : ℕ} {A : Finset ℕ} :
    label ∈ completeRoughLabelSet y A ↔
      (completeRoughRowFiber y A label).Nonempty := by
  constructor
  · rw [mem_completeRoughLabelSet]
    rintro ⟨a, ha, hlabel⟩
    exact ⟨a, mem_completeRoughRowFiber.mpr ⟨ha, hlabel⟩⟩
  · rintro ⟨a, ha⟩
    have haData := mem_completeRoughRowFiber.mp ha
    exact mem_completeRoughLabelSet.mpr
      ⟨a, haData.1, haData.2⟩

/-! ## Row support and constancy -/

/-- Every complete rough row is a subset of the original finite set. -/
theorem completeRoughRowFiber_subset
    (y : ℕ) (A : Finset ℕ) (label : ℕ) :
    completeRoughRowFiber y A label ⊆ A := by
  intro a ha
  exact (mem_completeRoughRowFiber.mp ha).1

/-- The integer rough label is constant throughout its row fiber. -/
theorem completeRoughLabel_eq_of_mem_rowFiber
    {y label a : ℕ} {A : Finset ℕ}
    (ha : a ∈ completeRoughRowFiber y A label) :
    completeRoughLabel y a = label :=
  (mem_completeRoughRowFiber.mp ha).2





/-! ## Exact finite partition -/

/-- Distinct attained labels have disjoint row fibers. -/
theorem completeRoughRowFibers_pairwiseDisjoint
    (y : ℕ) (A : Finset ℕ) :
    ((completeRoughLabelSet y A : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (completeRoughRowFiber y A) := by
  intro label _hlabel other _hother hne
  change Disjoint (completeRoughRowFiber y A label)
    (completeRoughRowFiber y A other)
  rw [Finset.disjoint_left]
  intro a haLabel haOther
  have hlabelEq : completeRoughLabel y a = label :=
    completeRoughLabel_eq_of_mem_rowFiber haLabel
  have hotherEq : completeRoughLabel y a = other :=
    completeRoughLabel_eq_of_mem_rowFiber haOther
  exact hne (hlabelEq.symm.trans hotherEq)

/-- The union of all attained-label row fibers is exactly `A`. -/
theorem completeRoughLabelSet_biUnion_rowFibers
    (y : ℕ) (A : Finset ℕ) :
    (completeRoughLabelSet y A).biUnion
        (completeRoughRowFiber y A) = A := by
  ext a
  constructor
  · intro ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨label, _hlabel, haRow⟩ := ha
    exact (completeRoughRowFiber_subset y A label) haRow
  · intro ha
    rw [Finset.mem_biUnion]
    refine ⟨completeRoughLabel y a, ?_, ?_⟩
    · exact mem_completeRoughLabelSet.mpr ⟨a, ha, rfl⟩
    · exact mem_completeRoughRowFiber.mpr ⟨ha, rfl⟩

/-! ## Additive partition identities -/

/-- Every additive weight on `A` is the sum of its weights row by row. -/
theorem sum_eq_sum_completeRoughRowFibers
    {M : Type*} [AddCommMonoid M]
    (y : ℕ) (A : Finset ℕ) (weight : ℕ → M) :
    ∑ a ∈ A, weight a =
      ∑ label ∈ completeRoughLabelSet y A,
        ∑ a ∈ completeRoughRowFiber y A label, weight a := by
  classical
  calc
    ∑ a ∈ A, weight a =
        ∑ a ∈ (completeRoughLabelSet y A).biUnion
          (completeRoughRowFiber y A), weight a := by
      rw [completeRoughLabelSet_biUnion_rowFibers]
    _ = ∑ label ∈ completeRoughLabelSet y A,
          ∑ a ∈ completeRoughRowFiber y A label, weight a := by
      exact Finset.sum_biUnion
        (completeRoughRowFibers_pairwiseDisjoint y A)







end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.SafePrimeCounting -/
section


/-!
# A prime-counting asymptotic with an audited dependency closure

The pinned auxiliary package contains stronger convenience theorems whose
transitive imports include unfinished declarations.  This file instead
derives `π(x) ~ x / log x` from the already audited `MediumPNT` route used by
`FriableAsymptotic.theta_error_isBigO_log_power` and Mathlib's elementary
comparison between `π` and `θ`.
-/

open Filter Topology Asymptotics

namespace Erdos390.WholePaper.SafePrimeCounting

private theorem div_log_isLittleO_id :
    (fun x : ℝ => x / Real.log x) =o[atTop] (fun x : ℝ => x) := by
  apply (isLittleO_iff_tendsto (fun x hx => by simp [hx])).mpr
  apply Real.tendsto_log_atTop.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp
  exact inv_mul_cancel₀ hlog

private theorem div_log_sq_isLittleO_div_log :
    (fun x : ℝ => x / Real.log x ^ 2) =o[atTop]
      (fun x : ℝ => x / Real.log x) := by
  apply (isLittleO_iff_tendsto (fun x hx => by
    apply div_eq_zero_iff.mpr
    rcases (div_eq_zero_iff.mp hx) with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by simp [hx]))).mpr
  apply Real.tendsto_log_atTop.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp
  exact inv_mul_cancel₀ hlog

theorem theta_sub_id_isLittleO :
    (Chebyshev.theta - id) =o[atTop] (id : ℝ → ℝ) := by
  have htheta :
      (Chebyshev.theta - id) =O[atTop]
        (fun x : ℝ => x / Real.log x) := by
    simpa using
      Erdos390.Full.FriableAsymptotic.theta_error_isBigO_log_power 1
  exact htheta.trans_isLittleO div_log_isLittleO_id

theorem theta_div_log_sub_main_isLittleO :
    (fun x : ℝ =>
      Chebyshev.theta x / Real.log x - x / Real.log x) =o[atTop]
        (fun x : ℝ => x / Real.log x) := by
  have hmul := theta_sub_id_isLittleO.mul_isBigO
    (isBigO_refl (fun x : ℝ => (Real.log x)⁻¹) atTop)
  apply hmul.congr'
  · exact Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, id_eq]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
  · exact Eventually.of_forall fun x => by
      simp only [id_eq]
      rw [div_eq_mul_inv]

theorem primeCounting_sub_main_isLittleO :
    (fun x : ℝ =>
      (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x) =o[atTop]
        (fun x : ℝ => x / Real.log x) := by
  have hpi :
      (fun x : ℝ =>
        (Nat.primeCounting ⌊x⌋₊ : ℝ) -
          Chebyshev.theta x / Real.log x) =o[atTop]
          (fun x : ℝ => x / Real.log x) :=
    Chebyshev.primeCounting_sub_theta_div_log_isBigO.trans_isLittleO
      div_log_sq_isLittleO_div_log
  have hadd := hpi.add theta_div_log_sub_main_isLittleO
  apply hadd.congr' (Eventually.of_forall fun x => by ring) (Eventually.of_forall fun _ => rfl)

/-- Safe real-variable prime number theorem. -/
theorem primeCounting_real_isEquivalent :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x : ℝ => x / Real.log x) :=
  primeCounting_sub_main_isLittleO

/-- Safe natural-variable form used to count the thirteen layers. -/
theorem primeCounting_nat_isEquivalent :
    (fun n : ℕ => (Nat.primeCounting n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) := by
  have h := primeCounting_real_isEquivalent.comp_tendsto
    tendsto_natCast_atTop_atTop
  refine (h.congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun n => by
      simp [Function.comp_apply, Nat.floor_natCast]
  · exact Eventually.of_forall fun n => by
      rfl

end Erdos390.WholePaper.SafePrimeCounting

end

/- Source module: Erdos390.WholePaper.UpperScale -/
section


/-!
# Elementary scale facts for the upper bound

This module isolates the exact ceiling and endpoint used on the upper-bound
side of the paper.  Every asymptotic statement is proved directly from
elementary real-logarithm limits.  No prime-counting input is used.
-/

open Filter Topology

namespace Erdos390.WholePaper

noncomputable section





/-- The elementary logarithmic comparison `log n / n → 0`, made public
for later upper-bound estimates. -/
theorem log_natCast_div_natCast_tendsto_zero :
    Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
  simpa only [Function.comp_apply, id_eq] using
    (Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).tendsto_div_nhds_zero

/-- The second-order scale `n / log n` diverges to infinity. -/
theorem secondOrderScale_tendsto_atTop :
    Tendsto secondOrderScale atTop atTop := by
  have hpos :
      ∀ᶠ n : ℕ in atTop,
        0 < Real.log (n : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_pos (Real.log_pos (by exact_mod_cast hn)) (by positivity)
  have hright :
      Tendsto
        (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))
        atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨log_natCast_div_natCast_tendsto_zero, hpos⟩
  apply hright.inv_tendsto_nhdsGT_zero.congr'
  exact Eventually.of_forall fun n ↦ by
    change (Real.log (n : ℝ) / (n : ℝ))⁻¹ =
      secondOrderScale n
    rw [secondOrderScale, inv_div]

/-- A pointwise positivity criterion for the second-order scale. -/
theorem secondOrderScale_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < secondOrderScale n := by
  rw [secondOrderScale]
  exact div_pos (by positivity)
    (Real.log_pos (by exact_mod_cast hn))

/-- Eventually the second-order scale is strictly positive. -/
theorem eventually_secondOrderScale_pos :
    ∀ᶠ n : ℕ in atTop, 0 < secondOrderScale n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact secondOrderScale_pos hn

/-- The second-order scale is sublinear. -/
theorem secondOrderScale_ratio_tendsto_zero :
    Tendsto
      (fun n : ℕ ↦ secondOrderScale n / (n : ℝ))
      atTop (nhds 0) := by
  have hinvLog :
      Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ))
        atTop (nhds 0) := by
    simpa only [one_div] using
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  apply hinvLog.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [secondOrderScale]
  have hnNe : (n : ℝ) ≠ 0 := by positivity
  have hlogNe : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hn)).ne'
  field_simp





/-- Ceiling changes `c n/log n` only by a negligible relative error. -/
theorem upperTailLength_normalized_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦
        (upperTailLength c n : ℝ) / secondOrderScale n)
      atTop (nhds c) := by
  simpa only [upperTailLength] using
    (tendsto_nat_ceil_mul_div_atTop (R := ℝ) hc.le).comp
      secondOrderScale_tendsto_atTop

/-- The chosen upper tail is `o(n)`. -/
theorem upperTailLength_ratio_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦ (upperTailLength c n : ℝ) / (n : ℝ))
      atTop (nhds 0) := by
  have hmul :=
    (upperTailLength_normalized_tendsto hc).mul
      secondOrderScale_ratio_tendsto_zero
  rw [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [eventually_secondOrderScale_pos,
      eventually_gt_atTop 1] with n hscale hn
  have hscaleNe : secondOrderScale n ≠ 0 := hscale.ne'
  have hnNe : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Hence the chosen tail length is eventually at most `n`. -/
theorem eventually_upperTailLength_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, upperTailLength c n ≤ n := by
  have hsmall := (upperTailLength_ratio_tendsto_zero hc).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hratio hn
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcast : (upperTailLength c n : ℝ) ≤ (n : ℝ) := by
    have hratioLe :
        (upperTailLength c n : ℝ) / (n : ℝ) ≤ 1 := hratio.le
    have := (div_le_iff₀ hnReal).mp hratioLe
    simpa only [one_mul] using this
  exact_mod_cast hcast



/-- A tail of length at most `n` gives an endpoint at most `3n`. -/
theorem upperEndpoint_le_three_mul {n h : ℕ} (hh : h ≤ n) :
    upperEndpoint n h ≤ 3 * n := by
  simp only [upperEndpoint]
  omega















end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.RoughHeadCompatibleFinitePoint -/
section


/-!
# The literal head-compatible finite raw point

This file constructs the first finite point in the guarded rough selector.
The upper block `E`, the high lower block `H`, and the broad lower block `J`
are literal natural-number half-open intervals.  Head freedom is imposed by
coprimality with the product of all primes up to `W`, and the raw weight is
defined pointwise from those finite sets.

The second half proves the exact deterministic identities used before any
HT--Saias or prime-number estimate: finite Möbius inclusion--exclusion,
reindexing of smooth multiples by division, and the resulting physical-block
shift through every divisor of the head modulus.
-/

open scoped BigOperators ArithmeticFunction.Moebius

namespace Erdos390.WholePaper

open Erdos390.Full.HeadPattern
open Erdos390.Full.StructuredCells

noncomputable section

/-! ## Literal physical intervals -/











/-- Under the paper's interval-size condition, the two raw blocks exhaust
the whole lower interval `(n,2n]`. -/
theorem roughRawCandidateSet_eq_Ioc
    {n h K : ℕ} (hKh : K * h ≤ n) :
    roughRawCandidateSet n h K = Finset.Ioc n (2 * n) := by
  ext a
  simp only [roughRawCandidateSet, roughHighLowerBlock,
    roughBroadLowerBlock, Finset.mem_union, Finset.mem_Ioc]
  omega









/-! ## The finite head and raw weights -/









/-- The head modulus is always positive, including for an empty head. -/
theorem roughHeadModulus_pos (W : ℕ) :
    0 < roughHeadModulus W := by
  rw [← roughHeadZeroPattern_modulus]
  exact Nat.pos_of_ne_zero (roughHeadZeroPattern W).modulus_ne_zero



/-- The complete zero-head stratum has strictly positive density. -/
theorem roughHeadDensity_pos (W : ℕ) :
    0 < roughHeadDensity W := by
  have hmod : (0 : ℝ) < (roughHeadModulus W : ℝ) := by
    exact_mod_cast roughHeadModulus_pos W
  have htot : (0 : ℝ) < ((roughHeadModulus W).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (roughHeadModulus_pos W)
  exact div_pos htot hmod























/-- The two physical pieces make the raw weight automatically feasible
whenever their two constant levels lie in `[0,1]`. -/
theorem roughHeadCompatibleRawWeight_mem_unitInterval
    {W n h K : ℕ} {α β L : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1)
    (hβ : 0 ≤ β / L ∧ β / L ≤ 1)
    (a : ℕ) :
    0 ≤ roughHeadCompatibleRawWeight W n h K α β L a ∧
      roughHeadCompatibleRawWeight W n h K α β L a ≤ 1 := by
  by_cases hcop : Nat.Coprime a (roughHeadModulus W)
  · rw [roughHeadCompatibleRawWeight, if_pos hcop]
    by_cases haHigh : a ∈ roughHighLowerBlock n h K
    · have haBroad : a ∉ roughBroadLowerBlock n h K := by
        intro haBroad
        exact Finset.disjoint_left.mp
          (roughHighLowerBlock_disjoint_roughBroadLowerBlock n h K)
          haHigh haBroad
      simpa [roughFiniteIndicator, haHigh, haBroad] using hα
    · by_cases haBroad : a ∈ roughBroadLowerBlock n h K
      · simpa [roughFiniteIndicator, haHigh, haBroad] using hβ
      · simp [roughFiniteIndicator, haHigh, haBroad]
  · simp [roughHeadCompatibleRawWeight, hcop]











/-! ## Exact head inclusion--exclusion and smooth physical shifts -/



/-- The head modulus is smooth at any cutoff `y ≥ W`; its divisors inherit
this property in the divisor-shift theorem below. -/
theorem roughHeadModulus_mem_smoothNumbers
    {W y : ℕ} (hWy : W ≤ y) :
    roughHeadModulus W ∈ Nat.smoothNumbers (y + 1) := by
  let P : Erdos390.Full.HeadPattern.Pattern := roughHeadZeroPattern W
  change P.modulus ∈ Nat.smoothNumbers (y + 1)
  apply modulus_mem_smoothNumbers P
  intro p hp
  change p ∈ primesUpTo W at hp
  exact (mem_primesUpTo.mp hp).2.trans hWy













end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.FixedModulusReducedResidueCount -/
section


/-!
# Fixed-modulus reduced-residue counts

This file proves the elementary `O_W(1)` input used in the rough selector
and in the tangent-list census.  A reduced-residue predicate is counted on
literal finite intervals by splitting the interval into complete periods
and one remainder.  Multiples of a number coprime to the fixed modulus are
then reindexed exactly by division.

There is no prime-number theorem, smooth-number estimate, or asymptotic
hypothesis in this module.  The final CRT-style error constant is the
explicit number `M + 1`, independent of the multiplier and the interval.
-/

namespace Erdos390.WholePaper

noncomputable section









/-! ## Exact periodic decomposition -/

















/-! ## Explicit fixed-period error -/







/-! ## Exact CRT reindexing and multiplier-independent error -/



/-- Integer quotient lengths differ from real division by less than one.
This is the only extra endpoint cost after the exact multiplication
reindexing. -/
theorem quotientIocLength_sub_realLengthDiv_abs_lt_one
    {D lo hi : ℕ} (hD : 0 < D) (hlohi : lo ≤ hi) :
    |(((hi / D - lo / D : ℕ) : ℝ)) -
        ((hi - lo : ℕ) : ℝ) / (D : ℝ)| < 1 := by
  have hquotient : lo / D ≤ hi / D := Nat.div_le_div_right hlohi
  have hDRealPos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast hD
  have hDReal : (D : ℝ) ≠ 0 := hDRealPos.ne'
  have hhi := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.mod_add_div hi D)
  have hlo := congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.mod_add_div lo D)
  simp only [Nat.cast_add, Nat.cast_mul] at hhi hlo
  have herror :
      (((hi / D - lo / D : ℕ) : ℝ)) -
          ((hi - lo : ℕ) : ℝ) / (D : ℝ) =
        ((lo % D : ℕ) : ℝ) / (D : ℝ) -
          ((hi % D : ℕ) : ℝ) / (D : ℝ) := by
    rw [Nat.cast_sub hquotient, Nat.cast_sub hlohi]
    field_simp [hDReal]
    nlinarith [hhi, hlo]
  have hloMod : ((lo % D : ℕ) : ℝ) / (D : ℝ) < 1 := by
    apply (div_lt_one hDRealPos).2
    exact_mod_cast Nat.mod_lt lo hD
  have hhiMod : ((hi % D : ℕ) : ℝ) / (D : ℝ) < 1 := by
    apply (div_lt_one hDRealPos).2
    exact_mod_cast Nat.mod_lt hi hD
  have hloModNonneg :
      0 ≤ ((lo % D : ℕ) : ℝ) / (D : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hDRealPos.le
  have hhiModNonneg :
      0 ≤ ((hi % D : ℕ) : ℝ) / (D : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hDRealPos.le
  rw [herror, abs_lt]
  constructor <;> linarith



/-! ## Paper-head specializations -/









end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.CompleteRoughDecomposition -/
section


/-!
# Complete rough/smooth decomposition

The complete rough label retains exactly the prime-power coordinates above
`y`.  This file defines the complementary literal quotient and proves that
the two pieces recover the original natural number, with exact complementary
factorizations and no auxiliary decomposition hypothesis.
-/

namespace Erdos390.WholePaper

noncomputable section



/-! ## Positivity, divisibility, and product recovery -/

/-- A complete rough label is always positive, including for `a = 0`, when
the empty factorization gives label `1`. -/
theorem completeRoughLabel_pos (y a : ℕ) :
    0 < completeRoughLabel y a := by
  rw [completeRoughLabel]
  apply Nat.prod_pow_pos_of_zero_notMem_support
  rw [Finsupp.notMem_support_iff, completeRoughSignature_apply]
  simp

theorem completeRoughLabel_ne_zero (y a : ℕ) :
    completeRoughLabel y a ≠ 0 :=
  (completeRoughLabel_pos y a).ne'

/-- Literal Finsupp form of the high-prime factorization. -/
theorem completeRoughLabel_factorization_eq_filter_gt (y a : ℕ) :
    (completeRoughLabel y a).factorization =
      a.factorization.filter (fun p ↦ y < p) := by
  simpa only [completeRoughSignature] using
    completeRoughLabel_factorization y a

/-- Coordinate form of the exact high-prime factorization. -/
theorem completeRoughLabel_factorization_apply (y a p : ℕ) :
    (completeRoughLabel y a).factorization p =
      if y < p then a.factorization p else 0 := by
  have h := congrArg (fun f : ℕ →₀ ℕ ↦ f p)
    (completeRoughLabel_factorization_eq_filter_gt y a)
  simpa only [Finsupp.filter_apply] using h

/-- The retained high-prime product is a literal divisor of the original
number. -/
theorem completeRoughLabel_dvd (y a : ℕ) :
    completeRoughLabel y a ∣ a := by
  by_cases ha : a = 0
  · rw [ha]
    exact dvd_zero _
  · rw [← Nat.factorization_le_iff_dvd
      (completeRoughLabel_ne_zero y a) ha,
      completeRoughLabel_factorization_eq_filter_gt]
    intro p
    rw [Finsupp.filter_apply]
    split_ifs <;> simp

/-- The requested multiplication direction: the original number is the
rough label times its literal complementary quotient. -/
theorem completeRough_decomposition (y a : ℕ) :
    a = completeRoughLabel y a * completeSmoothPart y a := by
  calc
    a = a / completeRoughLabel y a * completeRoughLabel y a :=
      (Nat.div_mul_cancel (completeRoughLabel_dvd y a)).symm
    _ = completeRoughLabel y a * (a / completeRoughLabel y a) :=
      Nat.mul_comm _ _
    _ = completeRoughLabel y a * completeSmoothPart y a := rfl

/-- Product recovery in the opposite orientation. -/
theorem completeRoughLabel_mul_completeSmoothPart (y a : ℕ) :
    completeRoughLabel y a * completeSmoothPart y a = a :=
  (completeRough_decomposition y a).symm

/-! ## The complementary low-prime factorization -/

/-- The quotient retains exactly the complementary coordinates `p ≤ y`. -/
theorem completeSmoothPart_factorization_eq_filter_le (y a : ℕ) :
    (completeSmoothPart y a).factorization =
      a.factorization.filter (fun p ↦ p ≤ y) := by
  rw [completeSmoothPart,
    Nat.factorization_div (completeRoughLabel_dvd y a),
    completeRoughLabel_factorization_eq_filter_gt]
  ext p
  simp only [Finsupp.filter_apply]
  by_cases hpLow : p ≤ y
  · have hpNotHigh : ¬y < p := Nat.not_lt_of_ge hpLow
    simp [hpLow, hpNotHigh]
  · have hpHigh : y < p := Nat.lt_of_not_ge hpLow
    simp [hpLow, hpHigh]

/-- Coordinate form of the exact low-prime factorization. -/
theorem completeSmoothPart_factorization_apply (y a p : ℕ) :
    (completeSmoothPart y a).factorization p =
      if p ≤ y then a.factorization p else 0 := by
  have h := congrArg (fun f : ℕ →₀ ℕ ↦ f p)
    (completeSmoothPart_factorization_eq_filter_le y a)
  simpa only [Finsupp.filter_apply] using h

/-- Nonzero high-part coordinates lie strictly above the cutoff. -/
theorem completeRoughLabel_factorization_support
    {y a p : ℕ}
    (hp : (completeRoughLabel y a).factorization p ≠ 0) :
    y < p := by
  rw [completeRoughLabel_factorization_apply] at hp
  by_contra hpHigh
  simp [hpHigh] at hp

/-- Nonzero smooth-part coordinates lie weakly below the cutoff. -/
theorem completeSmoothPart_factorization_support
    {y a p : ℕ}
    (hp : (completeSmoothPart y a).factorization p ≠ 0) :
    p ≤ y := by
  rw [completeSmoothPart_factorization_apply] at hp
  by_contra hpLow
  simp [hpLow] at hp

/-- Every prime divisor of the complete rough label is above `y`. -/
theorem prime_dvd_completeRoughLabel_gt
    {y a p : ℕ} (hp : p.Prime)
    (hpDvd : p ∣ completeRoughLabel y a) :
    y < p := by
  have hfactorPos := hp.factorization_pos_of_dvd
    (completeRoughLabel_ne_zero y a) hpDvd
  exact completeRoughLabel_factorization_support hfactorPos.ne'

/-- For a positive original number, the complementary quotient is positive. -/
theorem completeSmoothPart_pos {y a : ℕ} (ha : 0 < a) :
    0 < completeSmoothPart y a := by
  rw [completeSmoothPart]
  apply Nat.div_pos
  · exact Nat.le_of_dvd ha (completeRoughLabel_dvd y a)
  · exact completeRoughLabel_pos y a

/-- For a positive original number, the complementary quotient is literally
`(y+1)`-smooth in Mathlib's positive-number convention. -/
theorem completeSmoothPart_mem_smoothNumbers
    {y a : ℕ} (ha : 0 < a) :
    completeSmoothPart y a ∈ Nat.smoothNumbers (y + 1) := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpDvd
  have hfactorPos := hp.factorization_pos_of_dvd
    (completeSmoothPart_pos ha).ne' hpDvd
  have hpLow : p ≤ y :=
    completeSmoothPart_factorization_support hfactorPos.ne'
  omega

/-! ## Uniqueness and the smooth-label criterion -/

/-- Uniqueness of the decomposition under the literal complementary
factorization-support conditions. -/
theorem completeRoughDecomposition_unique
    {y a rough smooth : ℕ}
    (hrough : rough ≠ 0) (hsmooth : smooth ≠ 0)
    (hproduct : a = rough * smooth)
    (hroughSupport : ∀ p, rough.factorization p ≠ 0 → y < p)
    (hsmoothSupport : ∀ p, smooth.factorization p ≠ 0 → p ≤ y) :
    rough = completeRoughLabel y a ∧
      smooth = completeSmoothPart y a := by
  have hfactorization :
      a.factorization = rough.factorization + smooth.factorization := by
    rw [hproduct, Nat.factorization_mul hrough hsmooth]
  have hroughEq : rough = completeRoughLabel y a := by
    apply Nat.eq_of_factorization_eq' hrough
      (completeRoughLabel_ne_zero y a)
    rw [completeRoughLabel_factorization_eq_filter_gt]
    ext p
    have hcoordinate :=
      congrArg (fun f : ℕ →₀ ℕ ↦ f p) hfactorization
    simp only [Finsupp.add_apply] at hcoordinate
    rw [Finsupp.filter_apply]
    by_cases hpHigh : y < p
    · rw [if_pos hpHigh]
      have hsmoothZero : smooth.factorization p = 0 := by
        by_contra hsmoothNonzero
        exact (Nat.not_le_of_gt hpHigh)
          (hsmoothSupport p hsmoothNonzero)
      simpa only [hsmoothZero, add_zero] using hcoordinate.symm
    · rw [if_neg hpHigh]
      by_contra hroughNonzero
      exact hpHigh (hroughSupport p hroughNonzero)
  refine ⟨hroughEq, ?_⟩
  apply Nat.mul_left_cancel (completeRoughLabel_pos y a)
  calc
    completeRoughLabel y a * smooth = rough * smooth := by
      rw [hroughEq]
    _ = a := hproduct.symm
    _ = completeRoughLabel y a * completeSmoothPart y a :=
      completeRough_decomposition y a

/-- For positive `a`, the rough label is `1` exactly when `a` is
`(y+1)`-smooth. -/
theorem completeRoughLabel_eq_one_iff_mem_smoothNumbers
    {y a : ℕ} (ha : 0 < a) :
    completeRoughLabel y a = 1 ↔
      a ∈ Nat.smoothNumbers (y + 1) := by
  constructor
  · intro hlabel
    have haPart : a = completeSmoothPart y a := by
      simpa only [hlabel, one_mul] using
        completeRough_decomposition y a
    rw [haPart]
    exact completeSmoothPart_mem_smoothNumbers ha
  · intro haSmooth
    by_contra hlabel
    obtain ⟨p, hp, hpDvdLabel⟩ :=
      Nat.exists_prime_and_dvd hlabel
    have hpHigh : y < p :=
      prime_dvd_completeRoughLabel_gt hp hpDvdLabel
    have hpDvdA : p ∣ a :=
      hpDvdLabel.trans (completeRoughLabel_dvd y a)
    have hpLow :=
      (Nat.mem_smoothNumbers').mp haSmooth p hp hpDvdA
    omega



end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.RoughSaiasCanonicalRowBridge -/
section


/-!
# Canonical-row consumer for the weighted Saias block

The analytic four-endpoint expression is useful to the construction only
after it is tied back to the literal complete-rough row used by floating
rounding.  This file supplies that consumer-facing bridge.  The sum over a
canonical `rowSet` is identified unconditionally with the already-defined
literal raw row mass.  The upper quota minus that mass is then connected to
`roughPhysicalFriableCombination` and hence to the weighted Saias bound.

The upper endpoint identification is an exact equality.  Finite head
inclusion--exclusion and the fixed-head physical shift occur between the
literal raw mass and the density-scaled four-endpoint block in the paper,
so their error is retained as a separate explicit allowance.  It is not
silently folded into the HT--Saias hypothesis.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full

noncomputable section









/-- Multiplying an intrinsic complete-rough label by a positive smooth
integer leaves that complete rough label unchanged. -/
theorem completeRoughLabel_mul_eq_of_isCompleteRoughLabel_of_smooth
    {y label s : ℕ}
    (hlabel : IsCompleteRoughLabel y label)
    (hs : s ∈ Nat.smoothNumbers (y + 1)) :
    completeRoughLabel y (label * s) = label := by
  have hsPos : 0 < s :=
    (Nat.mem_smoothNumbers.mp hs).1.bot_lt
  have hsSupport : ∀ p, s.factorization p ≠ 0 → p ≤ y := by
    intro p hp
    have hpPrime : p.Prime := by
      by_contra hnotPrime
      rw [Nat.factorization_eq_zero_of_not_prime s hnotPrime] at hp
      exact hp rfl
    have hpDvd : p ∣ s := Nat.dvd_of_factorization_pos hp
    have hpLt := (Nat.mem_smoothNumbers').mp hs p hpPrime hpDvd
    omega
  have hunique := completeRoughDecomposition_unique
    (y := y) (a := label * s) (rough := label) (smooth := s)
      hlabel.1.ne' hsPos.ne' rfl hlabel.2 hsSupport
  exact hunique.1.symm



/-- A complete-rough label is coprime to the fixed head modulus whenever
the head cutoff is at most the smooth cutoff. -/
theorem isCompleteRoughLabel_coprime_roughHeadModulus
    {W y label : ℕ} (hWy : W ≤ y)
    (hlabel : IsCompleteRoughLabel y label) :
    Nat.Coprime label (roughHeadModulus W) := by
  by_contra hnot
  obtain ⟨p, hpPrime, hpLabel, hpHead⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpFactor := hpPrime.factorization_pos_of_dvd hlabel.1.ne' hpLabel
  have hpHigh : y < p := hlabel.2 p hpFactor.ne'
  have hheadSmooth : roughHeadModulus W ∈
      Nat.smoothNumbers (y + 1) :=
    roughHeadModulus_mem_smoothNumbers hWy
  have hpLow :=
    (Nat.mem_smoothNumbers').mp hheadSmooth p hpPrime hpHead
  omega



































end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.SafeShortIntervalPrimeCounting -/
section


/-!
# Safe prime counting in moving short intervals

This module extracts the short-interval consequence that is actually needed
for the bottom marker banks.  The proof does **not** subtract two copies of
the public `O(x / log(x)^2)` remainder for `pi`.  Such a subtraction would
leave an error on the same scale as the desired answer.

Instead, it subtracts the stronger audited estimates
`theta(x) - x = O(x / log(x)^2)`.  At asymptotically linear endpoints this
error is `o(n / log n)`.  The logarithmic weights on a prime interval are
then squeezed between the logarithms of its two endpoints.  Dividing those
weights out supplies the additional logarithm and gives an unweighted prime
count on the scale `n / (log n)^2`.
-/

open Filter Topology Asymptotics

namespace Erdos390.WholePaper.SafePrimeCounting

noncomputable section

















/-- The cardinality of a natural prime interval is the corresponding
difference of the totalized prime-counting function. -/
theorem prime_Ioc_card_eq_primeCounting_sub {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting a := by
  classical
  have hdiff :
      (Finset.Ioc a b).filter Nat.Prime =
        (Finset.range (b + 1)).filter Nat.Prime \
          (Finset.range (a + 1)).filter Nat.Prime := by
    ext prime
    by_cases hp : prime.Prime
    · simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff,
        Finset.mem_range, hp, and_true]
      omega
    · simp [hp]
  have hsubset :
      (Finset.range (a + 1)).filter Nat.Prime ⊆
        (Finset.range (b + 1)).filter Nat.Prime := by
    intro prime hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.1.trans_le (Nat.add_le_add_right hab 1), hp.2⟩
  rw [hdiff, Finset.card_sdiff_of_subset hsubset]
  simp only [Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range]





end

end Erdos390.WholePaper.SafePrimeCounting

end

/- Source module: Erdos390.WholePaper.BankBottomConcreteDemand -/
section


/-!
# Concrete request demand for the eight bottom bank pools

The formal floating-rounding theorem produces the sharper floor-log error box
`4 * log_2(M) * log_p(M)`.  We reserve the paper's ceiling-log,
endpoint-free box at `3n`.  A request is an actual signed bank
slot together with one of the four bottom moves; its sign selects the fixed
orientation pool.  Thus every one of the eight pool fibers has exactly
`sum_{p <= floor(n^(2/9))} beta_p` requests.

The analytic count is also proved here.  Primes below `(3n)^(1/5)` are
bounded trivially; their contribution is `o(n^(2/9))`.  Above that cutoff,
`clog_p(3n) <= 5`, while the safe PNT gives `pi(y) = O(y / log y)`.  Since
`log y` is a fixed positive fraction of `log n`, the total demand is
`O(y)`, hence negligible compared with `n / (log n)^2`.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section





































private theorem bankRoundingBeta_le_head
    {n p : ℕ} (hp : p.Prime) :
    bankRoundingBeta n p ≤
      4 * bankRoundingDepth n * bankRoundingDepth n := by
  have hclog : Nat.clog p (3 * n) ≤ Nat.clog 2 (3 * n) :=
    Nat.clog_anti_left Nat.one_lt_two hp.two_le
  rw [bankRoundingBeta, bankRoundingDepth]
  exact Nat.mul_le_mul_left (4 * Nat.clog 2 (3 * n)) hclog

private theorem bankRoundingBeta_le_tail
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hcut : bankRoundingHeadCutoff n < p) :
    bankRoundingBeta n p ≤ 20 * bankRoundingDepth n := by
  let root : ℝ := (3 * (n : ℝ)) ^ (1 / 5 : ℝ)
  have hrootPos : 0 < root := by
    dsimp [root]
    positivity
  have hrootLt : root < (p : ℝ) := by
    have hfloor : root < (bankRoundingHeadCutoff n : ℝ) + 1 := by
      simpa only [root, bankRoundingHeadCutoff] using
        (Nat.lt_floor_add_one root)
    have hsucc : bankRoundingHeadCutoff n + 1 ≤ p := by omega
    have hsuccR : (bankRoundingHeadCutoff n : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast hsucc
    exact hfloor.trans_le hsuccR
  have hrootPow : root ^ (5 : ℕ) = 3 * (n : ℝ) := by
    dsimp [root]
    calc
      ((3 * (n : ℝ)) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) =
          (3 * (n : ℝ)) ^ ((1 / 5 : ℝ) * (5 : ℕ)) :=
        (Real.rpow_mul_natCast (by positivity) _ _).symm
      _ = 3 * (n : ℝ) := by norm_num [Real.rpow_one]
  have hpowR : 3 * (n : ℝ) < (p : ℝ) ^ (5 : ℕ) := by
    rw [← hrootPow]
    exact pow_lt_pow_left₀ hrootLt hrootPos.le (by omega)
  have hpow : 3 * n < p ^ 5 := by exact_mod_cast hpowR
  have hclog : Nat.clog p (3 * n) ≤ 5 :=
    (Nat.clog_le_iff_le_pow hp.one_lt).2 hpow.le
  calc
    bankRoundingBeta n p =
        4 * bankRoundingDepth n * Nat.clog p (3 * n) := rfl
    _ ≤ 4 * bankRoundingDepth n * 5 :=
      Nat.mul_le_mul_left _ hclog
    _ = 20 * bankRoundingDepth n := by ring

/-- Exact finite beta-sum estimate underlying the asymptotic demand bound. -/
theorem bankBottomPaperDemand_le_majorant (n : ℕ) :
    bankBottomPaperDemand n ≤ bankBottomPaperDemandMajorant n := by
  classical
  let P := bankRoundingPrimeSupport n
  let head := P.filter (fun p ↦ p ≤ bankRoundingHeadCutoff n)
  let tail := P.filter (fun p ↦ ¬p ≤ bankRoundingHeadCutoff n)
  have hsplit :
      (∑ p ∈ P, bankRoundingBeta n p) =
        (∑ p ∈ head, bankRoundingBeta n p) +
          ∑ p ∈ tail, bankRoundingBeta n p := by
    simpa only [head, tail] using
      (P.sum_filter_add_sum_filter_not
        (fun p ↦ p ≤ bankRoundingHeadCutoff n)
        (fun p ↦ bankRoundingBeta n p)).symm
  have hheadPoint : ∀ p ∈ head,
      bankRoundingBeta n p ≤
        4 * bankRoundingDepth n * bankRoundingDepth n := by
    intro p hp
    exact bankRoundingBeta_le_head
      (bankRoundingPrimeSupport_prime (Finset.mem_filter.mp hp).1)
  have hheadCard : head.card ≤ bankRoundingHeadCutoff n + 1 := by
    have hsubset : head ⊆ Finset.range (bankRoundingHeadCutoff n + 1) := by
      intro p hp
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    simpa using Finset.card_le_card hsubset
  have hhead :
      (∑ p ∈ head, bankRoundingBeta n p) ≤
        (bankRoundingHeadCutoff n + 1) *
          (4 * bankRoundingDepth n * bankRoundingDepth n) := by
    calc
      (∑ p ∈ head, bankRoundingBeta n p) ≤
          head.card *
            (4 * bankRoundingDepth n * bankRoundingDepth n) := by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul head (fun p ↦ bankRoundingBeta n p)
            (4 * bankRoundingDepth n * bankRoundingDepth n) hheadPoint
      _ ≤ (bankRoundingHeadCutoff n + 1) *
          (4 * bankRoundingDepth n * bankRoundingDepth n) :=
        Nat.mul_le_mul_right _ hheadCard
  have htailPoint : ∀ p ∈ tail,
      bankRoundingBeta n p ≤ 20 * bankRoundingDepth n := by
    intro p hp
    by_cases hn : n = 0
    · subst n
      simp [bankRoundingBeta, bankRoundingDepth]
    · apply bankRoundingBeta_le_tail (Nat.pos_of_ne_zero hn)
        (bankRoundingPrimeSupport_prime (Finset.mem_filter.mp hp).1)
      exact Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
  have hPcard : P.card = Nat.primeCounting (yNat n) := by
    simpa only [P, bankRoundingPrimeSupport, Nat.primeCounting] using
      Nat.primesBelow_card_eq_primeCounting' (yNat n + 1)
  have htailCard : tail.card ≤ Nat.primeCounting (yNat n) := by
    rw [← hPcard]
    exact Finset.card_filter_le _ _
  have htail :
      (∑ p ∈ tail, bankRoundingBeta n p) ≤
        Nat.primeCounting (yNat n) * (20 * bankRoundingDepth n) := by
    calc
      (∑ p ∈ tail, bankRoundingBeta n p) ≤
          tail.card * (20 * bankRoundingDepth n) := by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul tail (fun p ↦ bankRoundingBeta n p)
            (20 * bankRoundingDepth n) htailPoint
      _ ≤ Nat.primeCounting (yNat n) *
          (20 * bankRoundingDepth n) :=
        Nat.mul_le_mul_right _ htailCard
  rw [bankBottomPaperDemand, bankBottomPaperDemandMajorant]
  change (∑ p ∈ P, bankRoundingBeta n p) ≤ _
  rw [hsplit]
  calc
    (∑ p ∈ head, bankRoundingBeta n p) +
        ∑ p ∈ tail, bankRoundingBeta n p ≤
      (bankRoundingHeadCutoff n + 1) *
          (4 * bankRoundingDepth n * bankRoundingDepth n) +
        Nat.primeCounting (yNat n) *
          (20 * bankRoundingDepth n) := Nat.add_le_add hhead htail
    _ = 4 * bankRoundingDepth n * bankRoundingDepth n *
          (bankRoundingHeadCutoff n + 1) +
        20 * bankRoundingDepth n * Nat.primeCounting (yNat n) := by ring

private theorem yNat_tendsto_atTop : Tendsto yNat atTop atTop := by
  have hy : Tendsto (fun n : ℕ ↦ y n) atTop atTop := by
    simpa [y] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp
        tendsto_natCast_atTop_atTop)
  exact tendsto_nat_floor_atTop.comp hy

private theorem eventually_y_half_le_yNat :
    ∀ᶠ n : ℕ in atTop, y n / 2 ≤ (yNat n : ℝ) := by
  have hyTop : Tendsto (fun n : ℕ ↦ y n) atTop atTop := by
    simpa [y] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp
        tendsto_natCast_atTop_atTop)
  filter_upwards [hyTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hyn
  have hfloor : y n < (yNat n : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

private theorem bankRoundingDepth_le_two_mul_log2
    {n : ℕ} (hn : 0 < n) :
    bankRoundingDepth n ≤ 2 * Nat.log2 (3 * n) := by
  have hX : 3 * n ≠ 0 := by omega
  have hone : 1 ≤ Nat.log 2 (3 * n) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hX).2 (by
      simpa only [pow_one] using (show 2 ≤ 3 * n by omega))
  have hceil : Nat.clog 2 (3 * n) ≤ (Nat.log 2 (3 * n)).succ :=
    Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self Nat.one_lt_two (3 * n)).le
  rw [bankRoundingDepth, Nat.log2_eq_log_two]
  omega

private theorem bankRoundingDepth_cast_le_two_logb
    {n : ℕ} (hn : 0 < n) :
    (bankRoundingDepth n : ℝ) ≤
      2 * (Real.log (3 * (n : ℝ)) / Real.log 2) := by
  have hnat := bankRoundingDepth_le_two_mul_log2 hn
  have hcast : (bankRoundingDepth n : ℝ) ≤
      2 * (Nat.log2 (3 * n) : ℝ) := by exact_mod_cast hnat
  have hfloor : (Nat.log2 (3 * n) : ℝ) ≤
      Real.logb 2 ((3 * n : ℕ) : ℝ) := Real.log2_le_logb (3 * n)
  calc
    (bankRoundingDepth n : ℝ) ≤ 2 * (Nat.log2 (3 * n) : ℝ) := hcast
    _ ≤ 2 * Real.logb 2 ((3 * n : ℕ) : ℝ) := by gcongr
    _ = 2 * (Real.log (3 * (n : ℝ)) / Real.log 2) := by
      norm_num [Real.logb]



private theorem bankRoundingDepth_isBigO_log_yNat :
    (fun n : ℕ ↦ (bankRoundingDepth n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (yNat n : ℝ)) := by
  apply IsBigO.of_bound (20 / Real.log 2)
  filter_upwards [eventually_ge_atTop 3,
      Erdos390.Full.FriableAsymptotic.eventually_one_fifth_L_le_log_yNat]
      with n hn hyLog
  have hnPos : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlogY : 0 < Real.log (yNat n : ℝ) := by
    have : 0 < (1 / 5 : ℝ) * L n := mul_pos (by norm_num) (by simpa [L])
    exact this.trans_le hyLog
  have hlogThree : Real.log 3 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogMul : Real.log (3 * (n : ℝ)) =
      Real.log 3 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) hnPos.ne'
  have hdepth := bankRoundingDepth_cast_le_two_logb
    (show 0 < n by omega)
  rw [hlogMul] at hdepth
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLn : L n ≤ 5 * Real.log (yNat n : ℝ) := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ bankRoundingDepth n),
    Real.norm_eq_abs, abs_of_nonneg hlogY.le]
  have hsum : Real.log 3 + Real.log (n : ℝ) ≤
      2 * Real.log (n : ℝ) := by linarith
  have hbase : (bankRoundingDepth n : ℝ) ≤
      (4 / Real.log 2) * L n := by
    calc
      (bankRoundingDepth n : ℝ) ≤
          2 * ((Real.log 3 + Real.log (n : ℝ)) / Real.log 2) := hdepth
      _ ≤ 2 * ((2 * Real.log (n : ℝ)) / Real.log 2) := by
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right hlogTwo).2 hsum) (by norm_num)
      _ = (4 / Real.log 2) * L n := by
        rw [L]
        ring
  calc
    (bankRoundingDepth n : ℝ) ≤
        (4 / Real.log 2) * L n := hbase
    _ ≤ (4 / Real.log 2) * (5 * Real.log (yNat n : ℝ)) :=
      mul_le_mul_of_nonneg_left hLn (by positivity)
    _ = (20 / Real.log 2) * Real.log (yNat n : ℝ) := by ring

private theorem bankRoundingHeadMajorant_isLittleO_yNat :
    (fun n : ℕ ↦
      ((4 * bankRoundingDepth n * bankRoundingDepth n *
        (bankRoundingHeadCutoff n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (yNat n : ℝ)) := by
  let headModel : ℕ → ℝ := fun n ↦
    (3 * (n : ℝ)) ^ (1 / 5 : ℝ) * Real.log (3 * (n : ℝ)) ^ 2
  have hheadO :
      (fun n : ℕ ↦
        ((4 * bankRoundingDepth n * bankRoundingDepth n *
          (bankRoundingHeadCutoff n + 1) : ℕ) : ℝ)) =O[atTop]
        headModel := by
    apply IsBigO.of_bound (32 / Real.log 2 ^ 2)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hroot : 1 ≤ (3 * (n : ℝ)) ^ (1 / 5 : ℝ) :=
      Real.one_le_rpow
        (by exact_mod_cast (show 1 ≤ 3 * n by omega)) (by norm_num)
    have hcutCast : (bankRoundingHeadCutoff n : ℝ) ≤
        (3 * (n : ℝ)) ^ (1 / 5 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hcut : (bankRoundingHeadCutoff n : ℝ) + 1 ≤
        2 * (3 * (n : ℝ)) ^ (1 / 5 : ℝ) := by linarith
    have hdepth := bankRoundingDepth_cast_le_two_logb hn
    have hlogNonneg : 0 ≤ Real.log (3 * (n : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * n by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ (4 * bankRoundingDepth n * bankRoundingDepth n *
          (bankRoundingHeadCutoff n + 1) : ℕ)),
      Real.norm_eq_abs, abs_of_nonneg (by
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    push_cast
    calc
      (4 : ℝ) * bankRoundingDepth n * bankRoundingDepth n *
          ((bankRoundingHeadCutoff n : ℝ) + 1) ≤
        4 * (2 * (Real.log (3 * (n : ℝ)) / Real.log 2)) *
          (2 * (Real.log (3 * (n : ℝ)) / Real.log 2)) *
            (2 * (3 * (n : ℝ)) ^ (1 / 5 : ℝ)) := by gcongr
      _ = (32 / Real.log 2 ^ 2) * headModel n := by
        dsimp [headModel]
        ring
  have hreal0 :
      (fun x : ℝ ↦ Real.log x ^ (2 : ℕ) * x ^ (1 / 5 : ℝ)) =o[atTop]
        (fun x : ℝ ↦ x ^ (1 / 45 : ℝ) * x ^ (1 / 5 : ℝ)) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop 2
        (by norm_num : (0 : ℝ) < 1 / 45)).mul_isBigO
          (isBigO_refl (fun x : ℝ ↦ x ^ (1 / 5 : ℝ)) atTop)
  have hreal :
      (fun x : ℝ ↦ x ^ (1 / 5 : ℝ) * Real.log x ^ 2) =o[atTop]
        (fun x : ℝ ↦ x ^ (2 / 9 : ℝ)) := by
    apply hreal0.congr'
    · exact Eventually.of_forall fun x ↦ by
        change Real.log x ^ (2 : ℕ) * x ^ (1 / 5 : ℝ) =
          x ^ (1 / 5 : ℝ) * Real.log x ^ (2 : ℕ)
        exact mul_comm (Real.log x ^ (2 : ℕ)) (x ^ (1 / 5 : ℝ))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_add hx]
      norm_num
  have hthreeTop : Tendsto (fun n : ℕ ↦ 3 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hmodel : headModel =o[atTop]
      (fun n : ℕ ↦ (3 * (n : ℝ)) ^ (2 / 9 : ℝ)) := by
    simpa only [headModel] using hreal.comp_tendsto hthreeTop
  have hscaledY :
      (fun n : ℕ ↦ (3 * (n : ℝ)) ^ (2 / 9 : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (yNat n : ℝ)) := by
    apply IsBigO.of_bound (2 * 3 ^ (2 / 9 : ℝ))
    filter_upwards [eventually_y_half_le_yNat,
        eventually_gt_atTop 0] with n hyFloor hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hthree :
        (3 * (n : ℝ)) ^ (2 / 9 : ℝ) =
          3 ^ (2 / 9 : ℝ) * y n := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hnR.le]
      rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ yNat n),
      hthree]
    have hyScaled : y n ≤ 2 * (yNat n : ℝ) := by linarith
    calc
      3 ^ (2 / 9 : ℝ) * y n ≤
          3 ^ (2 / 9 : ℝ) * (2 * (yNat n : ℝ)) :=
        mul_le_mul_of_nonneg_left hyScaled
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
      _ = (2 * 3 ^ (2 / 9 : ℝ)) * (yNat n : ℝ) := by ring
  exact (hheadO.trans_isLittleO hmodel).trans_isBigO hscaledY

private theorem bankRoundingTailMajorant_isBigO_yNat :
    (fun n : ℕ ↦
      ((20 * bankRoundingDepth n * Nat.primeCounting (yNat n) : ℕ) : ℝ))
      =O[atTop] (fun n : ℕ ↦ (yNat n : ℝ)) := by
  have hpnt0 :=
    SafePrimeCounting.primeCounting_nat_isEquivalent.comp_tendsto
      yNat_tendsto_atTop
  have hpnt :
      (fun n : ℕ ↦ (Nat.primeCounting (yNat n) : ℝ)) =O[atTop]
        (fun n : ℕ ↦
          (yNat n : ℝ) / Real.log (yNat n : ℝ)) := by
    simpa only [Function.comp_apply] using hpnt0.isBigO
  have hmul := bankRoundingDepth_isBigO_log_yNat.mul hpnt
  have hcore :
      (fun n : ℕ ↦
        (bankRoundingDepth n : ℝ) * Nat.primeCounting (yNat n)) =O[atTop]
        (fun n : ℕ ↦ (yNat n : ℝ)) := by
    apply hmul.congr' (Eventually.of_forall fun _n ↦ rfl)
    filter_upwards [yNat_tendsto_atTop.eventually (eventually_gt_atTop 1)]
        with n hY
    have hlog : Real.log (yNat n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hY)).ne'
    field_simp
  have h20 := hcore.const_mul_left (20 : ℝ)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h20

/-- The exact common request demand is `O(floor(n^(2/9)))`. -/
theorem bankBottomPaperDemand_isBigO_yNat :
    (fun n : ℕ ↦ (bankBottomPaperDemand n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (yNat n : ℝ)) := by
  have hmajorantPoint :
      (fun n : ℕ ↦ (bankBottomPaperDemand n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (bankBottomPaperDemandMajorant n : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ bankBottomPaperDemand n),
      Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ bankBottomPaperDemandMajorant n), one_mul]
    exact_mod_cast bankBottomPaperDemand_le_majorant n
  have hmajorant :
      (fun n : ℕ ↦ (bankBottomPaperDemandMajorant n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (yNat n : ℝ)) := by
    have hadd := (bankRoundingHeadMajorant_isLittleO_yNat.isBigO).add
      bankRoundingTailMajorant_isBigO_yNat
    apply hadd.congr'
    · exact Eventually.of_forall fun n ↦ by
        unfold bankBottomPaperDemandMajorant
        push_cast
        ring
    · exact Eventually.of_forall fun _n ↦ rfl
  exact hmajorantPoint.trans hmajorant











end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankBottomPaperComponents -/
section


/-!
# Actual bottom-bank components from the concrete marker matching

The capacity argument deliberately matches the rectangular upper-bound family
consisting of every signed slot and all four bottom rows.  The path belonging
to a small source prime does not use every one of those rows: source `3` uses
only `3→2→1`, and source `2` uses only `2→1`.  This file therefore separates
the full matched family from the literal relevant subfamily before forming any
set of used occurrences.

For every matched request we retain its actual prime marker, the two state
factors in the corresponding row, and its donor occurrence.  A finite set of
occurrence values is used, so in the last two rows the donor and the upper
state are literally one occurrence, rather than two tagged copies.  The only
global input is the already constructed injective marker matching.  All other
claims below are explicit interval, factorization, and large-prime arithmetic.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

/-! ## The literal relevant subfamily -/





















































/-! ## The deterministic truncated bottom path -/

























/-! ## A realization obtained from the actual matching -/





namespace BankBottomPaperRealization

variable {n M : ℕ} (realization : BankBottomPaperRealization n M)





























/-! The four paper rows, with the marker made explicit. -/













/-! ## Orientation-aware realized row and slot changes -/























end BankBottomPaperRealization

/-! ## Complete occurrence sets and rough signatures -/









namespace BankBottomPaperRealization

variable {n M : ℕ} (realization : BankBottomPaperRealization n M)























































end BankBottomPaperRealization

/-! ## Explicit local geometry and collision freedom -/



namespace BankBottomPaperRealization

variable {n M : ℕ} (realization : BankBottomPaperRealization n M)









/-! ## Relevant markers and marker-to-component uniqueness -/



























end BankBottomPaperRealization

/-! ## Cardinality bound for the actual relevant marker set -/







/-! ## Eventual local geometry and the terminal realized family -/

private theorem bankBottom_yNat_tendsto_atTop : Tendsto yNat atTop atTop := by
  have hy : Tendsto (fun n : ℕ ↦ y n) atTop atTop := by
    simpa [y] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 9)).comp
        tendsto_natCast_atTop_atTop)
  exact tendsto_nat_floor_atTop.comp hy

theorem eventually_bankBottom_six_le_yNat :
    ∀ᶠ n : ℕ in atTop, 6 ≤ yNat n :=
  bankBottom_yNat_tendsto_atTop.eventually (eventually_ge_atTop 6)





end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankOrdinaryPaperComponents -/
section


/-!
# Realized ordinary bank components

An ordinary matching supplies an actual pair `(P,u)` to every concrete path
request `q→b`.  This file materializes the three factor occurrences

* source state `P*q`,
* target state `P*b`, and
* backing donor `P*u`.

All three lie in `(n,M]` and have the same complete rough signature.  The
large prime marker is recovered uniquely from any realized occurrence, which
gives marker injectivity, donor-product injectivity, and collision-freedom
across requests, scales, and orientations.  Finally, cancellation of the
common marker turns the realized component changes back into the actual
finite path telescope.

The public names intentionally mirror `BankBottomPaperComponents`: a
realization object, factor-valued methods, an occurrence-kind enumeration,
and `occurrenceValue`.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

/-! ## Coarse global size bounds -/

/-- A prime path has at most `p` nonterminal component sources.  This coarse
bound is deliberately independent of the geometric-cell congestion bounds:
it is the convenient global estimate used when every ordinary marker is
guarded at once. -/
theorem bankOrdinaryPrimeCoreSources_card_le
    {p : ℕ} (hp : p.Prime) :
    (bankOrdinaryCoreSources p).card ≤ p := by
  by_cases hp5 : p ≤ 5
  · simp [bankOrdinaryCoreSources_of_le_five hp5]
  · have hp6 : 6 ≤ p := by omega
    have hpPower : ¬ IsPowerOfTwo p :=
      prime_not_isPowerOfTwo_of_five_le hp (by omega)
    have hsubset : bankOrdinaryCoreSources p ⊆ Finset.Icc 1 p := by
      intro source hsource
      have hspec := bankOrdinaryCoreSource_spec
        (show 5 ≤ p by omega) hpPower hsource
      exact Finset.mem_Icc.mpr
        ⟨(show 1 ≤ 6 by norm_num).trans hspec.1,
          bankOrdinaryCoreSource_le_start hsource⟩
    exact (Finset.card_le_card hsubset).trans (by simp)

/-- The number of signed beta slots is exactly twice the common one-sided
bottom demand. -/
theorem bankOrdinarySignedSlots_card_eq_two_mul_demand (n : ℕ) :
    Fintype.card (SignedBankSlot (bankRoundingBetaOnSupport n)) =
      2 * bankBottomPaperDemand n := by
  rw [Fintype.card_sigma]
  change (∑ p : bankRoundingPrimeSupport n,
    Fintype.card (Fin (bankRoundingBeta n p) ⊕ Fin (bankRoundingBeta n p))) = _
  simp only [Fintype.card_sum, Fintype.card_fin]
  calc
    (∑ p : ↑(bankRoundingPrimeSupport n),
        (bankRoundingBeta n p.1 + bankRoundingBeta n p.1)) =
        2 * ∑ p : ↑(bankRoundingPrimeSupport n),
          bankRoundingBeta n p.1 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _hp
            omega
    _ = 2 * bankBottomPaperDemand n := by
      congr 1
      simpa only [bankBottomPaperDemand] using
        (Finset.sum_attach (bankRoundingPrimeSupport n)
          (fun p ↦ bankRoundingBeta n p))

/-- The complete ordinary request family has the pointwise coarse bound
`2*yNat*sum beta`.  In particular, the source multiplicity contributes only
one additional factor of `yNat`. -/
theorem bankOrdinaryPaperRequests_card_le_two_mul_yNat_mul_demand
    (n : ℕ) :
    (bankOrdinaryPaperRequests n).card ≤
      2 * yNat n * bankBottomPaperDemand n := by
  rw [bankOrdinaryPaperRequests, Finset.card_univ, Fintype.card_sigma]
  calc
    (∑ slot : SignedBankSlot (bankRoundingBetaOnSupport n),
        Fintype.card ↑(bankOrdinaryCoreSources slot.1.1)) ≤
        ∑ _slot : SignedBankSlot (bankRoundingBetaOnSupport n),
          yNat n := by
            apply Finset.sum_le_sum
            intro slot _hslot
            simpa only [Fintype.card_coe] using
              (bankOrdinaryPrimeCoreSources_card_le
                  (bankRoundingPrimeSupport_prime slot.1.property)).trans
                (bankRoundingPrimeSupport_le_yNat slot.1.property)
    _ = Fintype.card
          (SignedBankSlot (bankRoundingBetaOnSupport n)) * yNat n := by
            simp
    _ = 2 * yNat n * bankBottomPaperDemand n := by
      rw [bankOrdinarySignedSlots_card_eq_two_mul_demand]
      ring

/-- Globally there are only `O(yNat²)` ordinary components.  This is the
coarse estimate needed to replace the cofactor of every ordinary marker,
without singling out a collision prefix. -/
theorem bankOrdinaryPaperRequests_card_isBigO_yNat_sq :
    (fun n : ℕ ↦ ((bankOrdinaryPaperRequests n).card : ℝ))
      =O[atTop] (fun n : ℕ ↦ (yNat n : ℝ) ^ 2) := by
  have hpoint :
      (fun n : ℕ ↦ ((bankOrdinaryPaperRequests n).card : ℝ))
        =O[atTop]
          (fun n : ℕ ↦
            2 * (yNat n : ℝ) * bankBottomPaperDemand n) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ (bankOrdinaryPaperRequests n).card),
      Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 2 * (yNat n : ℝ) * bankBottomPaperDemand n),
      one_mul]
    exact_mod_cast
      bankOrdinaryPaperRequests_card_le_two_mul_yNat_mul_demand n
  have hproduct :=
    (isBigO_refl (fun n : ℕ ↦ (yNat n : ℝ)) atTop).mul
      bankBottomPaperDemand_isBigO_yNat
  have hscaled := hproduct.const_mul_left (2 : ℝ)
  exact hpoint.trans (hscaled.congr'
    (Eventually.of_forall fun n ↦ by ring)
    (Eventually.of_forall fun n ↦ (pow_two (yNat n : ℝ)).symm))





/-! ## Arithmetic helpers for rough signatures -/









/-! ## Marker injectivity inherited from the orientation pools -/









/-! ## The public realization object and its actual factors -/



namespace BankOrdinaryPaperRealization











































































/-! ## The three actual occurrences and global collision-freedom -/







































/-! ## Realized component and signed-slot changes -/























end BankOrdinaryPaperRealization

/-! ## Eventual realized allocation -/



end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.CentralAnchorCutoff -/
section


/-!
# The fixed-prefix central-anchor cutoff

For a fixed prefix depth `R`, the paper splits the central prime blocks at
`n / (R + 1)`.  This file gives an explicit sufficient threshold for all
scale separations and then connects that literal cutoff directly to the
large-prime routing and central-anchor product APIs.
-/

open Filter
open scoped BigOperators

namespace Erdos390.WholePaper

noncomputable section







/-- At the explicit threshold, the cutoff is at least `4(R+1)`. -/
theorem four_mul_succ_le_centralAnchorCutoff
    {R n : ℕ} (hn : centralAnchorCutoffThreshold R ≤ n) :
    4 * (R + 1) ≤ centralAnchorCutoff R n := by
  rw [centralAnchorCutoff, Nat.le_div_iff_mul_le (by omega)]
  simpa only [centralAnchorCutoffThreshold, pow_two, mul_assoc] using hn



/-- The explicit threshold also puts `2n` strictly below the cutoff square. -/
theorem two_mul_lt_centralAnchorCutoff_sq
    {R n : ℕ} (hn : centralAnchorCutoffThreshold R ≤ n) :
    2 * n < (centralAnchorCutoff R n) ^ 2 := by
  let X := centralAnchorCutoff R n
  have hX : 4 * (R + 1) ≤ X := by
    simpa only [X] using four_mul_succ_le_centralAnchorCutoff hn
  have hXPos : 0 < X := by omega
  have hnUpper : n < (R + 1) * (X + 1) := by
    simpa only [X, centralAnchorCutoff] using
      Nat.lt_mul_div_succ n (by omega : 0 < R + 1)
  have hlinear : 2 * (R + 1) * (X + 1) ≤ X ^ 2 := by
    calc
      2 * (R + 1) * (X + 1) ≤ 2 * (R + 1) * (2 * X) := by
        exact Nat.mul_le_mul_left (2 * (R + 1)) (by omega)
      _ = (4 * (R + 1)) * X := by ring
      _ ≤ X * X := Nat.mul_le_mul_right X hX
      _ = X ^ 2 := by ring
  calc
    2 * n < 2 * ((R + 1) * (X + 1)) :=
      (Nat.mul_lt_mul_left (by omega : 0 < 2)).2 hnUpper
    _ = 2 * (R + 1) * (X + 1) := by ring
    _ ≤ X ^ 2 := hlinear







































end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperAnchorChangeBudget -/
section


/-!
# The cost of guarding every realized bank marker is negligible

The deliberately coarse global marker bound is `O(yNat²)`.  Since
`yNat² = o(n/log n)`, even changing every realized bank marker which meets
the fixed central prefix consumes only an arbitrarily small fixed fraction
of the central valuation reserve.
-/

open Filter Topology Asymptotics

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel

noncomputable section



theorem bankPaperAnchorMarkerBudget_isBigO_yNat_sq :
    (fun n : ℕ ↦ (bankPaperAnchorMarkerBudget n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (yNat n : ℝ) ^ 2) := by
  have hySq :
      (fun n : ℕ ↦ (yNat n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (yNat n : ℝ) ^ 2) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_bankBottom_six_le_yNat] with n hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ yNat n),
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (yNat n : ℝ)), one_mul]
    have hyOne : (1 : ℝ) ≤ yNat n := by exact_mod_cast (show 1 ≤ yNat n by omega)
    nlinarith [sq_nonneg ((yNat n : ℝ) - 1)]
  have hdemandSq := bankBottomPaperDemand_isBigO_yNat.trans hySq
  have hsum := bankOrdinaryPaperRequests_card_isBigO_yNat_sq.add
    (hdemandSq.const_mul_left (8 : ℝ))
  apply hsum.congr'
  · exact Eventually.of_forall fun n ↦ by
      simp only [bankPaperAnchorMarkerBudget, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
  · exact Eventually.of_forall fun _n ↦ rfl









end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalGuardLocalRowLedger -/
section


/-!
# Guard-local canonical rough-row ledger

This module isolates the finite bookkeeping that occurs when the paper
passes from the raw canonical rough candidates to the candidates left after
the numerical guards

`Gamma_num = anchors ∪ G_fix ∪ E_donor ∪ G_bank^0 ∪ G_bank^1`.

Only literal finite-set identities are proved here.  In particular, this
file does **not** assume or assert a local guard census, a lower bound for a
guarded broad pool, or enough guarded-row capacity for a corrected selector.
Those still-missing estimates are exposed at the end as named propositions.

The postcharge target is kept in `Real` form for the correction algebra and
in `Int` form for its exact integrality witness.  Its nonnegativity is a
finite consequence of the actual donor/base row-preserving bijection and of
the disjoint upper-tail backing of the fixed exceptional factors and donors.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel

noncomputable section

namespace BankPaperRealization

/-! ## Literal guarded candidates and row pieces -/













theorem roughCanonicalGuardedCandidateSet_disjoint_guardSet
    {c : ℝ} {depth n h : ℕ} {left right : ℕ → ℕ}
    {changed : Finset ℕ}
    (R : BankPaperRealization n (upperEndpoint n h))
    (certificate : GuardedCentralAnchorCertificate c depth n
      left right changed)
    (deltaStar : ℝ) (K : ℕ) :
    Disjoint
      (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
      (R.roughCanonicalGuardSet certificate deltaStar) := by
  exact Finset.sdiff_disjoint













/-! ## The donor/base row-preserving bijection -/









/-! ## Upper-tail ownership and the postcharge target -/





/-- Every non-smooth row is either active nonexceptional or exceptional.
No asymptotic hypothesis is needed for this literal order dichotomy. -/
theorem roughCanonical_activeNonexceptional_or_exceptional
    {n label : ℕ} {deltaStar : ℝ} (hlabel : label ≠ 1) :
    RoughCanonicalActiveNonexceptionalLabel n deltaStar label ∨
      RoughCanonicalExceptionalLabel n deltaStar label := by
  by_cases hactive :
      (n : ℝ) ^ deltaStar ≤ 2 * (n : ℝ) / (label : ℝ)
  · exact Or.inl ⟨hlabel, hactive⟩
  · exact Or.inr (lt_of_not_ge hactive)























/-! ## Exact local discrepancy ledger -/







/-! ## Exact support reduction for the local deletion set -/







/-! ## Explicit remaining finite/analytic obligations -/







end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalRawBroadSurplusAsymptotic -/
section


/-!
# Eventual raw broad-pool surplus on every active rough row

The tangent clean-list estimate is global in the common multiplier and
therefore cannot by itself give a lower bound in each complete rough row.
The rowwise input needed by the guard-capacity reduction is instead the
`active-clean-pool` estimate from Section 6 of the paper.  This file derives
that estimate from the already proved uniform de Bruijn bound and the
already proved fixed-head endpoint shift.

The proof has three quantitative layers.

* On a fixed-ratio interval `(A,B]`, the Dickman endpoint main term grows by
  a fixed positive multiple of `B-A`.  The uniform friable error is absorbed
  once `log y` is large.
* Exact head Möbius inversion and the fixed-divisor endpoint shift retain a
  fixed multiple of `A` in the head-free smooth interval.
* For an active label, `A = n / label` tends to infinity uniformly, while
  both `label / n` and `upperTailLength c n / n` tend to zero.  Consequently
  the broad pool dominates the literal upper-row quota and the three local
  guards.

The final theorem constructs
`RoughCanonicalActiveRawBroadSurplus ... 3 poolMinimum` for every fixed
`poolMinimum`, without a selector premise or an additional analytic
assumption.  The stronger linear real lower bound used to absorb that
constant is retained separately below.
-/

open Filter Topology
open scoped BigOperators ArithmeticFunction.Moebius

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.DickmanBasic
open Erdos390.Full.Scale
open Erdos390.Full.StructuredCells
open BankPaperRealization

noncomputable section

/-! ## A positive Dickman floor -/



/-- The fixed Dickman floor is strictly positive. -/
theorem roughCanonicalPoolDickmanFloor_pos :
    0 < roughCanonicalPoolDickmanFloor := by
  unfold roughCanonicalPoolDickmanFloor
  exact rho_pos_on_zero_five (by norm_num) le_rfl



/-! ## Growth of the unrestricted smooth interval -/





/-! ## Closing the fixed head -/









/-! ## Literal rough-row adapters -/



/-- The retained raw broad-pool density is strictly positive. -/
theorem roughCanonicalRawBroadPoolDensity_pos (W : Nat) :
    0 < roughCanonicalRawBroadPoolDensity W := by
  unfold roughCanonicalRawBroadPoolDensity
  exact div_pos
    (mul_pos (roughHeadDensity_pos W)
      roughCanonicalPoolDickmanFloor_pos) (by norm_num)









/-! ## Uniform paper-scale choices -/























end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankAnchorCollisionFree -/
section


/-!
# Collision freedom between the complete central anchors and the actual bank

The large-anchor branch recovers the common prime marker from the complete
rough factorization above `yNat`.  Once the marker is recovered, the guarded
central-cofactor certificate excludes the two incident state cores.

The residual branch uses the more rigid shape
`2^k * p^e`.  A bottom marker is already above the residual cutoff.  For an
ordinary marker, divisibility first forces the residual base prime to be the
marker; its marker valuation is then one, so cancellation would make the
ordinary state core a power of two, contrary to the path certificate.

Donor-only occurrences do not create an extra case: ordinary donors and the
two nonterminal bottom donors lie above `2n`, while terminal bottom donors
are literally their upper endpoint state.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel

noncomputable section

/-! ## The two eventual scale separations used by marker recovery -/

/-- The elementary square bound behind the separation
`yNat n < centralAnchorCutoff depth n`. -/
theorem bankAnchor_yNat_mul_self_le_self
    {n : ℕ} (hn : 1 ≤ n) : yNat n * yNat n ≤ n := by
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hyNonneg : 0 ≤ y n := Real.rpow_nonneg (by positivity) _
  have hyFloor : (yNat n : ℝ) ≤ y n := Nat.floor_le hyNonneg
  have hyFloorNonneg : (0 : ℝ) ≤ yNat n := by positivity
  have hsq : (yNat n : ℝ) ^ 2 ≤ y n ^ 2 :=
    (sq_le_sq₀ hyFloorNonneg hyNonneg).2 hyFloor
  have hpow : (n : ℝ) ^ (4 / 9 : ℝ) ≤ (n : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hnOne
        (by norm_num : (4 / 9 : ℝ) ≤ 1)
  rw [Erdos390.Full.Scale.y_pow_two] at hsq
  have hcast : ((yNat n * yNat n : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    simpa only [pow_two] using hsq.trans hpow
  exact_mod_cast hcast





/-- At the literal central-anchor threshold, the moving smooth cutoff is
strictly below the residual/large-prime cutoff. -/
theorem yNat_lt_centralAnchorCutoff_of_threshold
    {depth n : ℕ} (hn : 1 ≤ n)
    (hnCutoff : centralAnchorCutoffThreshold depth ≤ n) :
    yNat n < centralAnchorCutoff depth n := by
  have hySq := bankAnchor_yNat_mul_self_le_self hn
  have hcutSq := two_mul_lt_centralAnchorCutoff_sq hnCutoff
  nlinarith

theorem eventually_yNat_lt_centralAnchorCutoff (depth : ℕ) :
    ∀ᶠ n : ℕ in atTop, yNat n < centralAnchorCutoff depth n := by
  filter_upwards [eventually_ge_atTop 1,
      eventually_ge_atTop (centralAnchorCutoffThreshold depth)]
      with n hn hnCutoff
  exact yNat_lt_centralAnchorCutoff_of_threshold hn hnCutoff

/-! ## Arithmetic collision kernels -/



namespace BankPaperRealization



/-! ## Literal recovery of the incident cores from actual requests -/





















/-! ## Complete finite collision theorem -/





end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperPrechargeAsymptotic -/
section


/-!
# Negligible small-prime cost of the precharged bank

The precharged base product has valuation at most the global marker budget
times one binary logarithm at each prime.  Summing over all primes at most
`yNat` therefore costs at most

`yNat * bankPaperAnchorMarkerBudget * log₂ (3n)`.

This file proves that literal numerical majorant is little-o of the central
second-order scale.  The analytic core is the identity

`y³ log(n) / (n / log(n)) = log(n)² / n^(1/3)`,

followed by the standard fact that every fixed logarithmic power is
little-o of every positive power.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

/-! ## The cubic endpoint ratio -/



/-- The cubic model reduces exactly to `log(n)² / n^(1/3)`. -/
theorem bankPaperPrechargeCubicNormalizedCost_eq
    {n : ℕ} (hn : 1 < n) :
    bankPaperPrechargeCubicNormalizedCost n =
      L n ^ 2 / (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hL : 0 < L n := L_pos hn
  have hyPow : y n ^ 3 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      y n ^ 3 = ((n : ℝ) ^ (2 / 9 : ℝ)) ^ 3 := rfl
      _ = (n : ℝ) ^ ((2 / 9 : ℝ) * (3 : ℕ)) :=
        (Real.rpow_mul_natCast (Nat.cast_nonneg n)
          (2 / 9 : ℝ) 3).symm
      _ = (n : ℝ) ^ (2 / 3 : ℝ) := by norm_num
  have hpow :
      (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) =
        (n : ℝ) := by
    rw [← Real.rpow_add hnR]
    norm_num
  rw [bankPaperPrechargeCubicNormalizedCost, secondOrderScale,
    show Real.log (n : ℝ) = L n by rfl, hyPow]
  field_simp [hnR.ne', hL.ne',
    (Real.rpow_pos_of_pos hnR (1 / 3 : ℝ)).ne']
  nlinarith





/-! ## Integral cutoffs and the binary logarithm -/

/-- The integral cutoff is bounded by its real `n^(2/9)` model. -/
theorem bankPaperPrecharge_yNat_isBigO_y :
    (fun n : ℕ ↦ (yNat n : ℝ)) =O[atTop] y := by
  apply IsBigO.of_bound 1
  filter_upwards [] with n
  have hyNonneg : 0 ≤ y n := Real.rpow_nonneg (by positivity) _
  have hyFloor : (yNat n : ℝ) ≤ y n := Nat.floor_le hyNonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ yNat n),
    Real.norm_eq_abs, abs_of_nonneg hyNonneg, one_mul]
  exact hyFloor

/-- The literal binary logarithm in the valuation bound is `O(log n)`. -/
theorem natLog_two_three_mul_isBigO_L :
    (fun n : ℕ ↦ (Nat.log 2 (3 * n) : ℝ)) =O[atTop] L := by
  apply IsBigO.of_bound (2 / Real.log 2)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnPos : (0 : ℝ) < n := by positivity
  have hlogn : 0 ≤ L n :=
    (L_pos (show 1 < n by omega)).le
  have hlogThree : Real.log 3 ≤ L n := by
    rw [L]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogMul : Real.log (3 * (n : ℝ)) =
      Real.log 3 + L n := by
    rw [L, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hnPos.ne']
  have hdepth : (Nat.log 2 (3 * n) : ℝ) ≤
      Real.log (3 * (n : ℝ)) / Real.log 2 := by
    simpa only [Nat.log2_eq_log_two, Nat.cast_mul, Nat.cast_ofNat] using
      Real.log2_le_logb (3 * n)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ Nat.log 2 (3 * n)),
    Real.norm_eq_abs, abs_of_nonneg hlogn]
  rw [hlogMul] at hdepth
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (Nat.log 2 (3 * n) : ℝ) ≤
        (Real.log 3 + L n) / Real.log 2 := hdepth
    _ ≤ (2 / Real.log 2) * L n := by
      apply (div_le_iff₀ hlogTwo).2
      calc
        Real.log 3 + L n ≤ 2 * L n := by linarith
        _ = (2 / Real.log 2) * L n * Real.log 2 := by
          field_simp



/-! ## The concrete precharge cost -/











namespace BankPaperRealization









end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalGuardedBridgeConnector -/
section


/-!
# Canonical guarded selector to bridge-fit connector

This module joins the finite objects on the two sides of the Section 8/9
interface without asserting the missing selector theorem.

* `bankPaperCanonicalBridgeData` builds the literal `PaperBridgeFit.BridgeData`
  from an existing guarded structured sample, the canonical barycentric
  baseline, and the canonical regular-mesh partition.
* `BankPaperCanonicalGuardedBridgeSelectorConstructor` is the sole
  existential socket.  Its witness is an actual guarded selector satisfying
  the already defined rounded-selector tangent input and agreeing with the
  bridge baseline on the active structured sample.
* the projection and frozen-layer theorems derive the smooth integer quota,
  feasibility, row integrality, prime-band balance and support, tangent
  balance and pointwise/prefix bounds, the frozen feasibility ledger, and the
  total integer quota.  No one of those conclusions is repeated as a new
  premise.

The active structured sample need only be a subset of the guarded smooth row;
it is not silently identified with the whole row.  All other guarded
coordinates are retained in the frozen layer with their selector weights,
while the fixed exceptional factors have weight one.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.RegularMeshPrimeCutoffs
open Erdos390.Full.RegularRelativeMesh
open BankPaperRealization

noncomputable section

/-! ## Canonical bridge data -/















/-! ## Active values and integer row quotas -/



theorem mem_bankPaperCanonicalBridgeActiveValues
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    {B : BridgeData Head Band} {a : Nat} :
    a ∈ bankPaperCanonicalBridgeActiveValues B ↔
      ∃ m : B.sampleData.Sample, B.sampleData.value m = a := by
  simp [bankPaperCanonicalBridgeActiveValues]





/-! ## The sole missing constructor and all tangent projections -/





/-! ## Guarded smooth support -/

/-- A structured sample lying in `(n,2n]` whose values avoid the literal
numerical guards is a subset of the guarded smooth row. -/
theorem bankPaperCanonicalBridgeActiveValues_subset_guardedSmoothRow
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar : Real)
    (hKh : K * upperTailLength c B.sampleData.n <= B.sampleData.n)
    (hlower : forall m : B.sampleData.Sample,
      B.sampleData.n < B.sampleData.value m)
    (hupper : forall m : B.sampleData.Sample,
      B.sampleData.value m <= 2 * B.sampleData.n)
    (hnotGuard : forall m : B.sampleData.Sample,
      B.sampleData.value m ∉
        R.roughCanonicalGuardSet certificate deltaStar) :
    bankPaperCanonicalBridgeActiveValues B ⊆
      R.roughCanonicalGuardedRow certificate deltaStar K 1 := by
  intro a ha
  obtain ⟨m, hvalue⟩ :=
    mem_bankPaperCanonicalBridgeActiveValues.mp ha
  subst a
  apply mem_completeRoughRowFiber.mpr
  constructor
  · rw [BankPaperRealization.roughCanonicalGuardedCandidateSet,
      Finset.mem_sdiff, roughRawCandidateSet_eq_Ioc hKh]
    exact ⟨Finset.mem_Ioc.mpr ⟨hlower m, hupper m⟩,
      hnotGuard m⟩
  · exact (completeRoughLabel_eq_one_iff_mem_smoothNumbers
      (B.sampleData.value_pos m)).mpr
        (B.sampleData.value_mem_smoothNumbers m)







/-! ## Frozen layer and quota -/























/-! ## Baseline slack and ambient feasibility -/







end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.ExceptionalValuationSums -/
section


/-!
# Elementary finite valuation sums

This file records the two elementary estimates used when a fixed exceptional
integer contributes a factorization-coordinate charge (the `p`-adic charge
when `p` is prime).  The unweighted prefix is exactly the corresponding
factorization coordinate of a factorial.  Discrete summation by parts then
converts the same prefix estimate into a harmonic weighted bound.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

noncomputable section

/-- The total factorization coordinate of the positive integers at most `B`
is the same coordinate of `B!`.  For prime `p`, this is the usual `p`-adic
valuation identity; primality is not needed for the factorization identity. -/
theorem sum_factorization_Icc_eq_factorialFactorization (p B : ℕ) :
    (∑ b ∈ Finset.Icc 1 B, b.factorization p) =
      B.factorial.factorization p := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [← Finset.prod_Ico_id_eq_factorial]
  exact (Nat.factorization_prod_apply fun b hb ↦
    (Nat.ne_of_gt (Finset.mem_Ico.mp hb).1)).symm

/-- Natural-valued Legendre bound for the total valuation of
`1, ..., B`. -/
theorem sum_factorization_Icc_le_div_pred {p B : ℕ} (hp : p.Prime) :
    (∑ b ∈ Finset.Icc 1 B, b.factorization p) ≤ B / (p - 1) := by
  rw [sum_factorization_Icc_eq_factorialFactorization]
  exact Nat.factorization_factorial_le_div_pred hp B

/-- Real version of the elementary Legendre prefix bound. -/
theorem sum_factorization_Icc_cast_le_div_pred {p B : ℕ} (hp : p.Prime) :
    (∑ b ∈ Finset.Icc 1 B, (b.factorization p : ℝ)) ≤
      (B : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  calc
    (∑ b ∈ Finset.Icc 1 B, (b.factorization p : ℝ)) =
        ((∑ b ∈ Finset.Icc 1 B, b.factorization p : ℕ) : ℝ) := by
      simp only [Nat.cast_sum]
    _ ≤ ((B / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast sum_factorization_Icc_le_div_pred hp
    _ ≤ (B : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le

















/-- For primes, the `1/(p-1)` form costs at most a factor two compared with
`1/p`. -/
theorem one_div_prime_pred_le_two_div_prime {p : ℕ} (hp : p.Prime) :
    1 / ((p - 1 : ℕ) : ℝ) ≤ 2 / (p : ℝ) := by
  have hpReal : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hdNat : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hd : 0 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hdNat
  apply (div_le_div_iff₀ hd hpReal).2
  norm_num only [one_mul]
  exact_mod_cast (show p ≤ 2 * (p - 1) by omega)

/-- Convenient `O(B/p)` version of the unweighted valuation bound. -/
theorem sum_factorization_Icc_cast_le_two_mul_div_prime
    {p B : ℕ} (hp : p.Prime) :
    (∑ b ∈ Finset.Icc 1 B, (b.factorization p : ℝ)) ≤
      2 * (B : ℝ) / (p : ℝ) := by
  calc
    (∑ b ∈ Finset.Icc 1 B, (b.factorization p : ℝ)) ≤
        (B : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      sum_factorization_Icc_cast_le_div_pred hp
    _ = (B : ℝ) * (1 / ((p - 1 : ℕ) : ℝ)) := by ring
    _ ≤ (B : ℝ) * (2 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (one_div_prime_pred_le_two_div_prime hp)
        (Nat.cast_nonneg B)
    _ = 2 * (B : ℝ) / (p : ℝ) := by ring



end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.TangentPaperCleanListAbsorption -/
section


/-!
# Closing the paper-scale tangent clean-list inequality

This file fixes the moving parameters used in Section 9 of the paper:

* `h = upperTailLength c n = ceil(c n / log n)`;
* `Phead = roughHeadModulus W`;
* `X0 = ceil(n ^ deltaStar)`;
* `y = yNat n = floor(n ^ (2/9))`;
* `W < v <= u <= y` and `u / v <= r0 < 3/2`.

For fixed `W`, `K`, `c`, `r0`, and `deltaStar`, the head-density gap is

`roughHeadDensity W * (2 - r0)`.

We reserve one sixteenth of that gap as the effective list density.  A
slightly conservative explicit version of the paper's one-time cutoff makes
the canonical Selberg main term at most one quarter of the gap.  The
Lambda-squared endpoint remainder and the sharp bank deletion census are
then `o(n/u)`, uniformly for `u <= yNat n`.  The fixed-modulus endpoint loss,
the natural floors and ceilings, and `K*h` are absorbed at the same scale.

Consequently the final candidate-floor-versus-loss inequality is proved
eventually; it is not retained as a premise of the paper-facing wrapper.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

/-! ## Literal Section 9 parameters -/













/-- The safe ceiling changes the paper's real cutoff by strictly less than
one. -/
theorem tangentPaperExceptionalCutoff_cast_lt_add_one
    (deltaStar : ℝ) (n : ℕ) :
    (tangentPaperExceptionalCutoff deltaStar n : ℝ) <
      (n : ℝ) ^ deltaStar + 1 := by
  unfold tangentPaperExceptionalCutoff
  exact Nat.ceil_lt_add_one
    (Real.rpow_nonneg (Nat.cast_nonneg n) deltaStar)







/-! ## The harmonic main term -/





/-! ## Moving-scale negligibility -/





/-! ## Eventual exceptional-loss absorption -/





/-! ## The fixed-head candidate at the paper endpoints -/





/-! ## The literal candidate floor absorbs every canonical loss -/



/-! ## Paper-facing clean-list theorem with no arithmetic loss premise -/

namespace BankPaperRealization



end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperFixedExceptionalChargeAsymptotic -/
section


/-!
# Asymptotic package for the fixed exceptional low-prime charge

This file records the constants and scale arithmetic used after the finite
weighted Selberg decomposition of `G_fix` has been proved.  In the notation
of the paper,

* `paperExceptionalSelbergMainConstant` is `C_S`;
* `paperExceptionalSelbergRemainderConstant` is `C_R`;
* `paperExceptionalChargeConstant c` is `A_exc(c)`;
* `paperExceptionalChargeEpsilon deltaStar n` is the normalized
  endpoint/remainder coefficient.

The finite majorant below is obtained by composing the separate finite
rough/smooth-fibre argument with the elementary valuation-prefix estimates.
Nothing in this file assumes that the actual exceptional charge satisfies
that majorant.  We prove the finite charge bound and its analytic packaging,
together with the independent arithmetic support fact that, under the
displayed paper-range hypotheses, the actual low-prime charge is exactly
zero above twice the paper's literal real exceptional cutoff.  The
corresponding safe integral-cutoff statement is retained as a corollary.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

/-! ## Auditable paper constants -/

















/-! ## The finite Selberg output and its normalized remainder -/











/-! ## The endpoint remainder tends to zero -/





/-! ## Uniform packaging of the finite majorant -/

/-- Eventually the literal tail ceiling is at most `2cN`. -/
theorem eventually_upperTailLength_cast_le_two_mul_secondOrderScale
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (upperTailLength c n : ℝ) ≤
        2 * c * secondOrderScale n := by
  have hratio : ∀ᶠ n : ℕ in atTop,
      (upperTailLength c n : ℝ) / secondOrderScale n ≤
        2 * c :=
    (upperTailLength_normalized_tendsto hc).eventually
      (eventually_le_nhds (by linarith : c < 2 * c))
  filter_upwards [hratio, eventually_secondOrderScale_pos] with n hn hscale
  exact (div_le_iff₀ hscale).mp hn







/-! ## Exact support cutoff for the actual fixed charge -/







/-! ## Closing the finite weighted Selberg estimate -/













end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSectionEightActualDataConnector -/
section


/-!
# Actual-data connector for the Section 8 analytic ledger

The reduced Section 8 ledger still names the actual post-guard active mass
and the exact frozen mass/logarithmic ledgers.  The Proposition 8.7 actual-
data connector already supplies the finite decomposition needed to make
those objects literal: every guarded candidate is split into its active
seed and its frozen remainder.

This file adjoins the frozen integral factors, defines the resulting exact
total frozen mass and logarithmic contribution, and proves

`m0 + qTilde = #fixed + sum candidates preSelector`

whenever the actual active-measure constructor holds.  Consequently the
first frozen-baseline estimate reduces to the rough selector's literal
total-mass estimate.  For the canonical scaled seed, its active mass is
exactly the guarded smooth base.  Exact interval support then centers the
frozen logarithmic contribution, while the complete central-tail product
satisfies `logY = h * L + O(secondOrderScale)` by elementary factor bounds.
The generic interval-geometry theorem exposes the selector total-mass
estimate, and the final constructed-quota theorem proves that estimate from
the rough-stage frozen baseline ledger, nearest-integer construction, and
the existing `d = O(secondOrderScale / L)` theorem.

No abstract `qTilde`, `m0`, or `Lambda0` remains in the final theorem.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.Scale
open BankPaperRealization

noncomputable section

/-! ## Literal frozen mass and logarithmic contribution -/









/-! ## Families of literal actual data -/





/-! ## Elementary logarithmic geometry of the literal upper tail -/















/-! ## Centering the literal frozen logarithmic ledger -/















/-! ## Exact charged-selector row ledger -/

/-- Extend the complete-rough-row partition of `A` by zero across any
finite superset of its attained labels. -/
theorem sum_eq_sum_completeRoughRowFibers_of_labelSet_subset
    {M : Type*} [AddCommMonoid M]
    (y : Nat) (A labels : Finset Nat) (weight : Nat -> M)
    (hlabels : completeRoughLabelSet y A ⊆ labels) :
    (∑ a ∈ A, weight a) =
      ∑ label ∈ labels,
        ∑ a ∈ completeRoughRowFiber y A label, weight a := by
  classical
  rw [sum_eq_sum_completeRoughRowFibers]
  refine Finset.sum_subset hlabels ?_
  intro label _hlabel hlabelNotAttained
  have hempty : completeRoughRowFiber y A label = ∅ := by
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    exact hlabelNotAttained (mem_completeRoughLabelSet.mpr
      ⟨a, (mem_completeRoughRowFiber.mp ha).1,
        (mem_completeRoughRowFiber.mp ha).2⟩)
  rw [hempty]
  simp

































/-! ## The remaining actual analytic sources -/

















/-! ## Construction of the old Section 8 ledger -/













end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalActualActiveMeasureAdditiveRefinement -/
section


/-!
# Actual active measure carried by the protected additive refinement

The canonical scaled active seed has exact literal mass `q`.  The protected
additive refinement places its ambient push-forward below the pre-selector
by construction: on every active coordinate it is the active weight plus
the nonnegative protected constant `betaProt / L`.

This file joins those two independent facts.  It proves the minimized
coordinate-fit predicate, candidate nonnegativity, and hence the full
actual-active-measure constructor on the literal guarded candidate set.
The first connector below records the older, stronger hypothesis that all
structured active values lie in the guarded *broad* correction pool.  That
hypothesis is false for the nonzero paper head vertices: the correction pool
is head-free.  The second half of the file therefore gives the literal
paper-faithful placement.  It extends the protected refinement only on the
finite structured active image, which already lies in the guarded smooth
row, and leaves the old refinement unchanged on its whole correction pool.
Its exact capacity predicate is discharged either pointwise or from the
existing cell-density/base-weight bound.

No rounded-selector transport is asserted here.  Replacing a smooth row
can change its integer row sum and prime moments; those equalities are the
separate additive-ledger boundary recorded by the refinement module.
-/

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus

noncomputable section

namespace BankPaperRealization

/-! ## Pointwise fit and feasibility -/





/-! ## Full guarded actual-measure constructor -/



/-! ## Structured placement on the whole guarded smooth row

The broad correction pool is the head-free part of the smooth row, whereas
the structured sample contains the nonzero paper head vertices as well.  The
following selector therefore keeps the protected refinement on its original
pool and, at every remaining structured active value, installs precisely the
active seed (the protected layer is zero there). -/

/-- Fixed physical endpoints in `[1,2]` put every structured value in the
literal interval `(n,2n]`. -/
theorem bankPaperCanonicalStructuredValue_bounds_of_physicalIntervals
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    (I : PhysicalIntervals)
    (hlowerOne : forall sigma, 1 <= I.lower sigma)
    (hupperTwo : forall sigma, I.upper sigma <= 2)
    (hlo : forall sigma, B.sampleData.lo sigma =
      physicalBound (I.lower sigma) B.sampleData.n)
    (hhi : forall sigma, B.sampleData.hi sigma =
      physicalBound (I.upper sigma) B.sampleData.n) :
    (forall m : B.sampleData.Sample,
      B.sampleData.n < B.sampleData.value m) ∧
      forall m : B.sampleData.Sample,
        B.sampleData.value m <= 2 * B.sampleData.n := by
  constructor
  · intro m
    have hnlo : B.sampleData.n <=
        B.sampleData.lo (B.sampleData.cellOf m).2 := by
      rw [hlo]
      unfold physicalBound
      apply Nat.le_floor
      exact_mod_cast (show (B.sampleData.n : Real) <=
        I.lower (B.sampleData.cellOf m).2 *
          (B.sampleData.n : Real) by
        nlinarith [show (0 : Real) <= (B.sampleData.n : Real) by
          positivity,
          hlowerOne (B.sampleData.cellOf m).2])
    exact hnlo.trans_lt (B.sampleData.lo_lt_value m)
  · intro m
    let sigma := (B.sampleData.cellOf m).2
    have hvalue : B.sampleData.value m <=
        physicalBound (I.upper sigma) B.sampleData.n := by
      simpa only [sigma, hhi] using B.sampleData.value_le_hi m
    have hupperPos : 0 < I.upper sigma :=
      (I.lower_pos sigma).trans (I.lower_lt_upper sigma)
    have hfloor :
        (physicalBound (I.upper sigma) B.sampleData.n : Real) <=
          I.upper sigma * (B.sampleData.n : Real) := by
      unfold physicalBound
      exact Nat.floor_le
        (mul_nonneg hupperPos.le (by positivity))
    have htwo : I.upper sigma * (B.sampleData.n : Real) <=
        2 * (B.sampleData.n : Real) :=
      mul_le_mul_of_nonneg_right (hupperTwo sigma) (by positivity)
    have hbound : physicalBound (I.upper sigma) B.sampleData.n <=
        2 * B.sampleData.n := by
      have hcast := hfloor.trans htwo
      exact_mod_cast hcast
    exact hvalue.trans hbound

/-- Physical fixed-partition endpoints, pointwise rough-guard avoidance, and the rough tail
inequality place every structured head cell in the guarded smooth row. -/
theorem bankPaperCanonicalStructuredActiveValues_subset_guardedSmoothRow_of_physicalIntervals
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar : Real) (I : PhysicalIntervals)
    (hlowerOne : forall sigma, 1 <= I.lower sigma)
    (hupperTwo : forall sigma, I.upper sigma <= 2)
    (hlo : forall sigma, B.sampleData.lo sigma =
      physicalBound (I.lower sigma) B.sampleData.n)
    (hhi : forall sigma, B.sampleData.hi sigma =
      physicalBound (I.upper sigma) B.sampleData.n)
    (hKh : K * upperTailLength c B.sampleData.n <= B.sampleData.n)
    (hnotGuard : forall m : B.sampleData.Sample,
      B.sampleData.value m ∉
        R.roughCanonicalGuardSet certificate deltaStar) :
    bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
      R.roughCanonicalGuardedRow certificate deltaStar K 1 := by
  have hbounds := bankPaperCanonicalStructuredValue_bounds_of_physicalIntervals
    B I hlowerOne hupperTwo hlo hhi
  intro a ha
  apply bankPaperCanonicalBridgeActiveValues_subset_guardedSmoothRow
    B R certificate deltaStar hKh hbounds.1 hbounds.2 hnotGuard
  exact mem_bankPaperCanonicalBridgeActiveValues.mpr
    (mem_bankPaperCanonicalStructuredActiveValues.mp ha)











/-- If both possible modification supports are known to lie in the smooth
row, the extended selector leaves every coordinate outside that row equal to
the supplied base selector. -/
theorem bankPaperCanonicalGuardedStructuredAdditivePlacementSelector_eq_base_outside_smoothRow
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    {deltaStar betaProt : Real} (baseSelector : Nat -> Real)
    (activeSeed : B.sampleData.Sample -> Real)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar K 1)
    {a : Nat}
    (ha : a ∉ R.roughCanonicalGuardedRow certificate deltaStar K 1) :
    bankPaperCanonicalGuardedStructuredAdditivePlacementSelector (K := K)
        B R certificate deltaStar betaProt baseSelector activeSeed a =
      baseSelector a := by
  have hnotActive :
      a ∉ bankPaperCanonicalStructuredActiveValues B.sampleData := by
    intro hactive
    exact ha (hactiveSmooth hactive)
  have hnotPool :
      a ∉ R.roughCanonicalGuardedBroadCorrectionPool certificate
        deltaStar B.sampleData.W K 1 := by
    intro hpool
    exact ha
      (R.roughCanonicalGuardedBroadCorrectionPool_subset_guardedRow
        certificate deltaStar B.sampleData.W K 1 hpool)
  rw [bankPaperCanonicalGuardedStructuredAdditivePlacementSelector_apply_of_not_mem
      (K := K) B R certificate baseSelector activeSeed hnotActive,
    bankPaperCanonicalGuardedSmoothAdditiveRefinement_apply_of_not_mem
      B R certificate baseSelector activeSeed hnotPool]







/-! ## Exact frozen remainder of the corrected placement -/











/-! ## Exact coordinate capacity and selector feasibility -/









/-! ## Full guarded constructor with the corrected placement -/









end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSmoothAdditivePlacement -/
section


/-!
# Paper-faithful placement boundary for the guarded smooth refinement

The smooth bridge in the paper does not preserve the medium-prime moments
of an earlier provisional selector.  It freezes the protected layer,
redistributes the active mass while preserving the smooth-row ledger and
the moments outside the tangent band, and then fits the medium-prime band
moments.  Proposition 8.7 supplies that latter fit.

Accordingly, the pre-selector part of the actual endpoint theorem needs
only complete-row integrality and deficit support outside the medium-prime
band.  Its older statement accepted a full rounded-selector tangent input,
although the proof used only those two fields.  This file records the
weaker exact theorem, constructs the minimized ledger from the paper's two
literal zero-head cells, and proves the exact scaled structured head-cell
moments.  It then resolves the support boundary--the nonzero head cells lie
in the smooth row, not in its head-free correction subpool--by transporting
a signed ledger over the whole smooth row for the corrected selector.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.PrimeSums
open Erdos390.Full.RegularMeshPrimeCutoffs
open Erdos390.Full.RegularRelativeMesh

noncomputable section

namespace BankPaperRealization



/-! ## Exact finite algebra for the two zero-head pools -/





















/-! ## The head-free correction-pool ledger -/











/-! ## Structured head-cell realization -/



















/-! ## Exact support boundary -/



/-! ## Signed whole-smooth-row placement ledger -/







/-- The signed smooth-row moment is exactly the change of the weighted
candidate sum.  The corrected placement equals the base selector off the
smooth row once the structured image is known to lie in that row. -/
theorem sum_guardedCandidates_structuredAdditivePlacement_factorization_sub_base_eq_moment
    {Head GeoBand : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype GeoBand] [DecidableEq GeoBand]
    (B : BridgeData Head GeoBand)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    {deltaStar betaProt : Real} (baseSelector : Nat -> Real)
    (activeSeed : B.sampleData.Sample -> Real)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar K 1)
    (q : Nat) :
    (∑ a ∈ R.roughCanonicalGuardedCandidateSet certificate deltaStar K,
        bankPaperCanonicalGuardedStructuredAdditivePlacementSelector (K := K)
            B R certificate deltaStar betaProt baseSelector activeSeed a *
          (a.factorization q : Real)) -
        ∑ a ∈ R.roughCanonicalGuardedCandidateSet certificate deltaStar K,
          baseSelector a * (a.factorization q : Real) =
      bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment (K := K)
        B R certificate deltaStar betaProt baseSelector activeSeed q := by
  rw [← Finset.sum_sub_distrib]
  have hsmooth :
      R.roughCanonicalGuardedRow certificate deltaStar K 1 ⊆
        R.roughCanonicalGuardedCandidateSet certificate deltaStar K := by
    intro a ha
    exact (mem_completeRoughRowFiber.mp ha).1
  calc
    (∑ a ∈ R.roughCanonicalGuardedCandidateSet certificate deltaStar K,
        (bankPaperCanonicalGuardedStructuredAdditivePlacementSelector (K := K)
              B R certificate deltaStar betaProt baseSelector activeSeed a *
            (a.factorization q : Real) -
          baseSelector a * (a.factorization q : Real))) =
      ∑ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K 1,
        (bankPaperCanonicalGuardedStructuredAdditivePlacementSelector (K := K)
              B R certificate deltaStar betaProt baseSelector activeSeed a *
            (a.factorization q : Real) -
          baseSelector a * (a.factorization q : Real)) := by
      symm
      apply Finset.sum_subset hsmooth
      intro a _haCandidate haNotSmooth
      rw [
        bankPaperCanonicalGuardedStructuredAdditivePlacementSelector_eq_base_outside_smoothRow
          B R certificate baseSelector activeSeed hactiveSmooth haNotSmooth]
      ring
    _ = bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment (K := K)
        B R certificate deltaStar betaProt baseSelector activeSeed q := by
      unfold
        bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment
      apply Finset.sum_congr rfl
      intro a _ha
      ring

/-- Exact transport of the literal selector valuation deficit under the
corrected whole-row placement. -/
theorem bankPaperCanonicalSelectorValuationDeficit_structuredAdditivePlacement_eq_sub_moment
    {Head GeoBand : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype GeoBand] [DecidableEq GeoBand]
    (B : BridgeData Head GeoBand)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (fixed : Finset Nat)
    {deltaStar betaProt : Real} (baseSelector : Nat -> Real)
    (activeSeed : B.sampleData.Sample -> Real)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar K 1)
    (q : Nat) :
    bankPaperCanonicalSelectorValuationDeficit R certificate fixed
        (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
        (bankPaperCanonicalGuardedStructuredAdditivePlacementSelector (K := K)
          B R certificate deltaStar betaProt baseSelector activeSeed) q =
      bankPaperCanonicalSelectorValuationDeficit R certificate fixed
          (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
          baseSelector q -
        bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment (K := K)
          B R certificate deltaStar betaProt baseSelector activeSeed q := by
  have hmoment :=
    sum_guardedCandidates_structuredAdditivePlacement_factorization_sub_base_eq_moment
      (betaProt := betaProt)
      B R certificate baseSelector activeSeed hactiveSmooth q
  unfold bankPaperCanonicalSelectorValuationDeficit
  rw [← hmoment]
  ring

























end BankPaperRealization

/-! ## Weaker actual-endpoint preselector interface -/



namespace BankPaperRealization







end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.RoughSaiasSignedFractionalAbel -/
section


/-!
# Signed fractional correction and finite Abel decomposition for the Saias defect

This file goes one level below
`RoughSaiasReverseNormalFormDefectInvLogSqBound`.  It never assumes a bound
for that defect.  Instead it keeps the quotient fractional correction with
its sign, separates the reverse defect into a continuous normal-form prime
sum and that signed correction, and applies the project's existing finite
theta Abel identity to the continuous prime sum.

The resulting quantitative theorem assumes only a cumulative theta-error
bound.  Its right side is the explicit endpoint-plus-variation ledger for the
Saias theta weight.  Thus the remaining inverse-log-square problem is a
deterministic estimate for the displayed signed Abel center, not a renamed
copy of the original defect bound.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full

noncomputable section

/-! ## One quotient: retain the fractional correction with its sign -/











/-! ## The reverse defect as continuous part plus signed correction -/







/-! ## Exact finite theta Abel identity -/

















/-! ## The floor/frac-paired natural theta weight -/



























/-! ## Quantitative theta transfer, without a defect-bound premise -/













/-! ## Closed fourth-power theta specialization -/



theorem roughSaiasThetaFourthPowerConstant_pos :
    0 < roughSaiasThetaFourthPowerConstant :=
  (Classical.choose_spec
    (FriableAsymptotic.exists_primeLogSumUpTo_error_bound (4 : ℝ))).1









end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.RoughSaiasSharpCanonicalRowPaperScale -/
section


/-!
# Canonical sharp Saias row-scale geometry

This file specializes the closed sharp endpoint and fixed-head estimates to
the paper's literal balanced raw point.  The high-block multiplicity is
written as `K0 + 1`, so its positivity is built into the data rather than
assumed separately.
-/

open Filter Topology
open scoped BigOperators ArithmeticFunction.Moebius

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.DickmanBasic
open Erdos390.Full.Scale
open Erdos390.Full.StructuredCells

noncomputable section

/-! ## Uniform control of the literal balanced coefficient -/



/-- A lower bound for the integral tail gives a constant bound for the
balanced high-block coefficient. -/
theorem roughHeadBalancedAlpha_abs_le_of_tail_lower
    {W n h K : ℕ} {beta L c : ℝ}
    (hc : 0 < c) (hn : 0 < n) (hK : 0 < K) (hL : 0 < L)
    (htail : c * (n : ℝ) / L ≤ (h : ℝ)) :
    |roughHeadBalancedAlpha W n h K beta L| ≤
      1 / ((K : ℝ) * roughHeadDensity W) +
        |beta| / ((K : ℝ) * c) := by
  have hdelta : 0 < roughHeadDensity W := roughHeadDensity_pos W
  have hnReal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hKReal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have htailPos : 0 < c * (n : ℝ) / L := by positivity
  have hhReal : (0 : ℝ) < (h : ℝ) := htailPos.trans_le htail
  have hden :
      0 < (K : ℝ) * (h : ℝ) := mul_pos hKReal hhReal
  have hsubCast :
      (((n - K * h : ℕ) : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n (K * h)
  have hsubCastNonneg :
      (0 : ℝ) ≤ (((n - K * h : ℕ) : ℝ)) := by
    positivity
  have hnum :
      |(h : ℝ) / roughHeadDensity W -
          (beta / L) * (((n - K * h : ℕ) : ℝ))| ≤
        (h : ℝ) / roughHeadDensity W +
          |beta| / L * (n : ℝ) := by
    calc
      |(h : ℝ) / roughHeadDensity W -
          (beta / L) * (((n - K * h : ℕ) : ℝ))| ≤
        |(h : ℝ) / roughHeadDensity W| +
          |(beta / L) * (((n - K * h : ℕ) : ℝ))| :=
        abs_sub _ _
      _ = (h : ℝ) / roughHeadDensity W +
          (|beta| / L) * (((n - K * h : ℕ) : ℝ)) := by
        rw [abs_div, abs_of_pos hdelta, abs_of_nonneg hhReal.le,
          abs_mul, abs_div, abs_of_pos hL,
          abs_of_nonneg hsubCastNonneg]
      _ ≤ (h : ℝ) / roughHeadDensity W +
          |beta| / L * (n : ℝ) := by
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsubCast
            (div_nonneg (abs_nonneg beta) hL.le))
  have hcross : c * (n : ℝ) ≤ (h : ℝ) * L := by
    have := (div_le_iff₀ hL).mp htail
    simpa only [mul_comm] using this
  have hnDiv : (n : ℝ) ≤ ((h : ℝ) * L) / c :=
    (le_div_iff₀ hc).2 (by
      calc
        (n : ℝ) * c = c * (n : ℝ) := by ring
        _ ≤ (h : ℝ) * L := hcross)
  have hratio :
      (n : ℝ) / ((h : ℝ) * L) ≤ 1 / c := by
    calc
      (n : ℝ) / ((h : ℝ) * L) ≤
          (((h : ℝ) * L) / c) / ((h : ℝ) * L) :=
        div_le_div_of_nonneg_right hnDiv
          (mul_nonneg hhReal.le hL.le)
      _ = 1 / c := by field_simp
  unfold roughHeadBalancedAlpha
  norm_num only [Nat.cast_mul]
  rw [abs_div, abs_of_pos hden]
  calc
    |(h : ℝ) / roughHeadDensity W -
        (beta / L) * (((n - K * h : ℕ) : ℝ))| /
          ((K : ℝ) * (h : ℝ)) ≤
      ((h : ℝ) / roughHeadDensity W +
        |beta| / L * (n : ℝ)) /
          ((K : ℝ) * (h : ℝ)) :=
        (div_le_div_iff_of_pos_right hden).2 hnum
    _ = 1 / ((K : ℝ) * roughHeadDensity W) +
        (|beta| / (K : ℝ)) *
          ((n : ℝ) / ((h : ℝ) * L)) := by
      field_simp [hdelta.ne', hKReal.ne', hhReal.ne', hL.ne']
    _ ≤ 1 / ((K : ℝ) * roughHeadDensity W) +
        (|beta| / (K : ℝ)) * (1 / c) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hratio
          (div_nonneg (abs_nonneg beta) hKReal.le))
    _ = 1 / ((K : ℝ) * roughHeadDensity W) +
        |beta| / ((K : ℝ) * c) := by
      field_simp [hKReal.ne', hc.ne']

/-- With the paper tail and the positive multiplicity `K0+1`, the
balanced coefficient is uniformly bounded by a constant chosen before
`n`. -/
theorem roughHeadBalancedAlpha_succ_abs_le
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 2 ≤ n) :
    |roughHeadBalancedAlpha W n (upperTailLength c n) (K0 + 1)
        beta (L n)| ≤
      1 / (((K0 + 1 : ℕ) : ℝ) * roughHeadDensity W) +
        |beta| / (((K0 + 1 : ℕ) : ℝ) * c) := by
  have hL : 0 < L n := L_pos (by omega)
  have htail :
      c * (n : ℝ) / L n ≤ (upperTailLength c n : ℝ) := by
    rw [upperTailLength]
    calc
      c * (n : ℝ) / L n = c * secondOrderScale n := by
        unfold secondOrderScale L
        ring
      _ ≤ (Nat.ceil (c * secondOrderScale n) : ℝ) :=
        Nat.le_ceil (c * secondOrderScale n)
  exact roughHeadBalancedAlpha_abs_le_of_tail_lower
    hc (by omega) (by omega) hL htail

/-! ## Fixed constants for the three row ledgers -/



theorem roughBalancedAlphaConstant_nonneg
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c) :
    0 ≤ roughBalancedAlphaConstant W K0 c beta := by
  unfold roughBalancedAlphaConstant
  have hK : (0 : ℝ) <
      (((K0 + 1 : ℕ) : ℝ)) := by positivity
  have hdelta : 0 < roughHeadDensity W :=
    roughHeadDensity_pos W
  positivity











/-! ## Quotient and logarithmic geometry -/

/-- A natural quotient differs from the corresponding real quotient by
strictly less than one. -/
theorem roughNatQuotient_sub_realQuotient_abs_lt_one
    {N r : ℕ} (hr : 0 < r) :
    |(((N / r : ℕ) : ℝ)) - (N : ℝ) / (r : ℝ)| < 1 := by
  have hrReal : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hle :
      (((N / r : ℕ) : ℝ)) ≤ (N : ℝ) / (r : ℝ) :=
    Nat.cast_div_le
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hdecomp :=
    congrArg (fun z : ℕ ↦ (z : ℝ)) (Nat.div_add_mod N r)
  norm_num only [Nat.cast_add, Nat.cast_mul] at hdecomp
  have hmod : (((N % r : ℕ) : ℝ)) < (r : ℝ) := by
    exact_mod_cast Nat.mod_lt N hr
  calc
    (N : ℝ) / (r : ℝ) - ((N / r : ℕ) : ℝ) =
        ((N % r : ℕ) : ℝ) / (r : ℝ) := by
      field_simp [hrReal.ne']
      nlinarith
    _ < 1 := (div_lt_one hrReal).2 hmod

/-- The real quotient lies below the natural quotient plus one. -/
theorem roughRealQuotient_lt_natQuotient_add_one
    {N r : ℕ} (hr : 0 < r) :
    (N : ℝ) / (r : ℝ) < ((N / r : ℕ) : ℝ) + 1 := by
  have hfloor :=
    roughNatQuotient_sub_realQuotient_abs_lt_one
      (N := N) hr
  rw [abs_lt] at hfloor
  linarith

























/-! ## The balanced Dickman main ledger -/





/-! ## The weighted sharp Saias transition ledger -/



/-! ## Absorption of the sharp fixed-head divisor sum -/



/-! ## One unified canonical raw-row allowance -/

theorem roughCanonicalSharpMainRowScaleConstant_nonneg
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c) :
    0 ≤ roughCanonicalSharpMainRowScaleConstant W K0 c beta := by
  unfold roughCanonicalSharpMainRowScaleConstant
  have hA :=
    roughBalancedAlphaConstant_nonneg W K0 (beta := beta) hc
  have hK : (0 : ℝ) ≤ (((K0 + 1 : ℕ) : ℝ)) := by positivity
  positivity

theorem roughCanonicalSharpTransitionRowScaleConstant_nonneg
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c) :
    0 ≤ roughCanonicalSharpTransitionRowScaleConstant W K0 c beta := by
  unfold roughCanonicalSharpTransitionRowScaleConstant
  have hA :=
    roughBalancedAlphaConstant_nonneg W K0 (beta := beta) hc
  have hC : 0 ≤ roughSaiasSharpDefectConstant := by
    unfold roughSaiasSharpDefectConstant
    have htheta : 0 ≤ roughSaiasThetaFourthPowerConstant :=
      roughSaiasThetaFourthPowerConstant_pos.le
    positivity
  positivity

theorem roughCanonicalSharpHeadDivisorRowScaleConstant_nonneg
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c)
    {d : ℕ} (hd : 0 < d) :
    0 ≤ roughCanonicalSharpHeadDivisorRowScaleConstant
      W K0 d c beta := by
  unfold roughCanonicalSharpHeadDivisorRowScaleConstant
  have hA :=
    roughBalancedAlphaConstant_nonneg W K0 (beta := beta) hc
  have hC : 0 ≤ roughSaiasSharpDefectConstant := by
    unfold roughSaiasSharpDefectConstant
    have htheta : 0 ≤ roughSaiasThetaFourthPowerConstant :=
      roughSaiasThetaFourthPowerConstant_pos.le
    positivity
  have hdReal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hd)
  positivity

theorem roughCanonicalSharpHeadRowScaleConstant_nonneg
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c) :
    0 ≤ roughCanonicalSharpHeadRowScaleConstant W K0 c beta := by
  unfold roughCanonicalSharpHeadRowScaleConstant
  apply Finset.sum_nonneg
  intro d hdMem
  exact mul_nonneg (abs_nonneg _)
    (roughCanonicalSharpHeadDivisorRowScaleConstant_nonneg
      W K0 (beta := beta) hc (Nat.pos_of_mem_divisors hdMem))

theorem roughCanonicalSharpUnifiedRowScaleConstant_nonneg
    (W K0 : ℕ) {c beta : ℝ} (hc : 0 < c) :
    0 ≤ roughCanonicalSharpUnifiedRowScaleConstant W K0 c beta := by
  unfold roughCanonicalSharpUnifiedRowScaleConstant
  exact add_nonneg
    (add_nonneg
      (roughCanonicalSharpMainRowScaleConstant_nonneg
        W K0 (beta := beta) hc)
      (roughCanonicalSharpTransitionRowScaleConstant_nonneg
        W K0 (beta := beta) hc))
    (roughCanonicalSharpHeadRowScaleConstant_nonneg
      W K0 (beta := beta) hc)



end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalNonsmoothSlackClosure -/
section


/-!
# Canonical nonsmooth endpoint-slack closure

This module connects the sharp balanced raw-row estimate to the literal
guarded constant-pool correction used at the actual Proposition 8.7
endpoint.

There are two finite guard estimates.  The sharp one assumes the usual
raw-point box and proves that passing through all numerical guards changes
one active row discrepancy by at most `2`.  The assumption-free one uses
the already proved uniform absolute bound for the balanced coefficient and
gives a fixed (slightly larger) numerator constant.  The latter is the
version used in the eventual theorem, so no unproved eventual feasibility
of `roughHeadBalancedAlpha` is hidden in the endpoint-slack conclusion.

The final bounds use the paper split

`beta = betaProt + betaAct`, `0 < betaAct`, `sigma <= betaProt`.

Thus the lower nonsmooth margin has the fixed strict reserve `betaAct/L`.
The upper margin follows once `L` exceeds the fixed sum of the parameters.
-/

namespace Erdos390.WholePaper

open Erdos390.Full.Scale
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Filter Topology
open scoped BigOperators

noncomputable section

namespace BankPaperRealization

/-! ## Active rows contain no fixed exceptional factor -/









/-! ## The sharp finite `+2` guard numerator -/



/-! ## An assumption-free fixed guard numerator -/



theorem roughCanonicalBalancedRawWeightGuardBound_nonneg
    (W K0 : Nat) {c beta : Real} (hc : 0 < c) :
    0 <= roughCanonicalBalancedRawWeightGuardBound W K0 c beta := by
  unfold roughCanonicalBalancedRawWeightGuardBound
  exact add_nonneg
    (roughBalancedAlphaConstant_nonneg W K0 (beta := beta) hc)
    (abs_nonneg beta)





theorem roughCanonicalBalancedGuardNumeratorConstant_pos
    (W K0 : Nat) {c beta : Real} (hc : 0 < c) :
    0 < roughCanonicalBalancedGuardNumeratorConstant W K0 c beta := by
  unfold roughCanonicalBalancedGuardNumeratorConstant
  have hbound :=
    roughCanonicalBalancedRawWeightGuardBound_nonneg
      W K0 (beta := beta) hc
  positivity



end BankPaperRealization

/-! ## Eventual sharp raw-row estimate on every active canonical row -/









namespace BankPaperRealization

/-! ## From the raw numerator to the guarded correction density -/











/-! ## The eventual paper beta/sigma nonsmooth bounds -/













end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalTopFrozenRoundedSourceStateConnector -/
section


/-!
# Nearest-integer source state for the frozen-top selector

The finite frozen-top source at mass `qTilde` has the paper's literal
smooth-row mass, but that mass need not be an integer.  The initialization
step replaces `qTilde` by

`q0 = nearestInteger(mFrozen + qTilde) - mFrozen`.

This connector proves the exact part of that handoff:

* changing the scaled seed from `qTilde` to `q0` changes no nonsmooth row;
* the new smooth-row total is the declared nearest integer;
* the charged nonsmooth-row equations therefore imply integrality of every
  complete rough row; and
* feasibility and exact target agreement outside the tangent prime band
  then package the result as `BankPaperCanonicalSelectorSourceState`.

The last two properties are retained as explicit premises.  They are not
consequences of row-mass rounding: feasibility is pointwise, while target
agreement is a prime-valuation identity.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus

noncomputable section

namespace BankPaperRealization

/-! ## The exact frozen mass and nearest-integer source -/













/-! ## Nonsmooth rows are independent of the active seed -/



/-- On an active nonexceptional nonsmooth guarded row, the frozen-top source
is the explicit postcharge corrected row weight. -/
theorem bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop_apply_of_mem_nonsmoothRow
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth K label : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar betaProt alpha betaTotal : Real)
    (oldSeed : B.sampleData.Sample -> Real) {a : Nat}
    (hactive :
      RoughCanonicalActiveNonexceptionalLabel
        B.sampleData.n deltaStar label)
    (ha : a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label) :
    bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop (K := K)
        B R certificate deltaStar betaProt alpha betaTotal oldSeed a =
      R.roughCanonicalGuardedPostchargeRowCorrectedWeight certificate
        deltaStar B.sampleData.W K label alpha betaTotal B.L a := by
  have haLabel :
      completeRoughLabel (yNat B.sampleData.n) a = label :=
    (mem_completeRoughRowFiber.mp ha).2
  have hnotSmoothPool :
      a ∉ R.roughCanonicalGuardedBroadCorrectionPool certificate
        deltaStar B.sampleData.W K 1 := by
    intro haSmooth
    have haSmoothRow :
        a ∈ R.roughCanonicalGuardedRow certificate deltaStar K 1 :=
      R.roughCanonicalGuardedBroadCorrectionPool_subset_guardedRow
        certificate deltaStar B.sampleData.W K 1 haSmooth
    have haSmoothLabel :
        completeRoughLabel (yNat B.sampleData.n) a = 1 :=
      (mem_completeRoughRowFiber.mp haSmoothRow).2
    exact hactive.1 (haLabel.symm.trans haSmoothLabel)
  have haNotOne :
      completeRoughLabel (yNat B.sampleData.n) a ≠ 1 := by
    intro haOne
    exact hactive.1 (haLabel.symm.trans haOne)
  have hnonexceptional :
      ¬ RoughCanonicalExceptionalLabel
        B.sampleData.n deltaStar label :=
    not_lt_of_ge hactive.2
  unfold bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop
  unfold bankPaperCanonicalTwoZeroHeadCellSourceSelector
  rw [if_neg hnotSmoothPool]
  unfold bankPaperCanonicalGlobalCorrectedOutsideSelectorWithTop
  rw [if_neg haNotOne, haLabel, if_neg hnonexceptional]

/-- On an exceptional nonsmooth guarded row, the frozen-top source is
pointwise zero. -/
theorem bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop_apply_of_mem_exceptionalNonsmoothRow
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth K label : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar betaProt alpha betaTotal : Real)
    (oldSeed : B.sampleData.Sample -> Real) {a : Nat}
    (hlabel : label ≠ 1)
    (hexceptional :
      RoughCanonicalExceptionalLabel B.sampleData.n deltaStar label)
    (ha : a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label) :
    bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop (K := K)
        B R certificate deltaStar betaProt alpha betaTotal oldSeed a = 0 := by
  have haLabel :
      completeRoughLabel (yNat B.sampleData.n) a = label :=
    (mem_completeRoughRowFiber.mp ha).2
  have hnotSmoothPool :
      a ∉ R.roughCanonicalGuardedBroadCorrectionPool certificate
        deltaStar B.sampleData.W K 1 := by
    intro haSmooth
    have haSmoothRow :
        a ∈ R.roughCanonicalGuardedRow certificate deltaStar K 1 :=
      R.roughCanonicalGuardedBroadCorrectionPool_subset_guardedRow
        certificate deltaStar B.sampleData.W K 1 haSmooth
    have haSmoothLabel :
        completeRoughLabel (yNat B.sampleData.n) a = 1 :=
      (mem_completeRoughRowFiber.mp haSmoothRow).2
    exact hlabel (haLabel.symm.trans haSmoothLabel)
  have haNotOne :
      completeRoughLabel (yNat B.sampleData.n) a ≠ 1 := by
    intro haOne
    exact hlabel (haLabel.symm.trans haOne)
  unfold bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop
  unfold bankPaperCanonicalTwoZeroHeadCellSourceSelector
  rw [if_neg hnotSmoothPool]
  unfold bankPaperCanonicalGlobalCorrectedOutsideSelectorWithTop
  rw [if_neg haNotOne, haLabel, if_pos hexceptional]



/-! ## Exact smooth and nonsmooth row ledgers -/











/-! ## Exact feasibility transport through the two zero cells -/



/-! ## Complete-row integrality and the source-state handoff -/







end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedGuardResidual -/
section


/-!
# Signed exceptional and guard residual ledger

This module gives literal names to the two signed terms in the final rough
residual identity.  They are intentionally separate from the nonnegative
fixed-factor charge used for divisibility.

`roughCanonicalSignedExceptionalResidual` is the exceptional-row portion of
the raw upper-minus-lower comparison.  The order of its two finite sums is
not replaced by a sum of absolute values.  `roughCanonicalAggregateGuardResidual`
is the paper's three-term guard difference: restored raw weights deleted in
nonexceptional rows, restored exceptional donors, and the negative bank-base
charge.

The exact four-term sign convention and its triangle reduction are proved at
the end.  The aggregate guard term is bounded and absorbed unconditionally
from the literal finite census, and the correction-pool valuation census is
also closed by the global Legendre prefix bound.  The genuinely signed
exceptional estimate and the uniform correction-density estimate remain
exposed as named propositions rather than being confused with the already
proved nonnegative exceptional charge bound.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Elementary finite valuation envelopes -/







/-! ## Literal signed exceptional term -/











/-! ## Literal aggregate guard difference -/

















/-! ## A uniform finite guard-profile bound -/







/-- The finite guard majorant is nonnegative at every endpoint. -/
theorem roughCanonicalAggregateGuardResidualMajorant_nonneg (n : Nat) :
    0 ≤ roughCanonicalAggregateGuardResidualMajorant n := by
  unfold roughCanonicalAggregateGuardResidualMajorant
  positivity



/-! ## Uniform absorption of the guard majorant -/



/-- The normalized guard model is exactly `log(n)^3/n^(1/3)`. -/
theorem bankPaperGuardCubicNormalizedCost_eq
    {n : Nat} (hn : 1 < n) :
    bankPaperGuardCubicNormalizedCost n =
      L n ^ 3 / (n : Real) ^ (1 / 3 : Real) := by
  calc
    bankPaperGuardCubicNormalizedCost n =
        L n * bankPaperPrechargeCubicNormalizedCost n := by
      unfold bankPaperGuardCubicNormalizedCost
      unfold bankPaperPrechargeCubicNormalizedCost
      ring
    _ = L n * (L n ^ 2 / (n : Real) ^ (1 / 3 : Real)) := by
      rw [bankPaperPrechargeCubicNormalizedCost_eq hn]
    _ = L n ^ 3 / (n : Real) ^ (1 / 3 : Real) := by ring

/-- The normalized cubic guard model tends to zero. -/
theorem bankPaperGuardCubicNormalizedCost_tendsto_zero :
    Tendsto bankPaperGuardCubicNormalizedCost atTop (nhds 0) := by
  have hreal : Tendsto
      (fun x : Real ↦
        Real.log x ^ (3 : Real) / x ^ (1 / 3 : Real))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (3 : Real)
      (by norm_num : (0 : Real) < 1 / 3)).tendsto_div_nhds_zero
  have hnat : Tendsto
      (fun n : Nat ↦
        Real.log (n : Real) ^ 3 / (n : Real) ^ (1 / 3 : Real))
      atTop (nhds 0) := by
    simpa [Real.rpow_natCast] using
      hreal.comp tendsto_natCast_atTop_atTop
  apply hnat.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  simpa only [L] using
    (bankPaperGuardCubicNormalizedCost_eq hn).symm

/-- Equivalently, `y^3*L^2` is little-o of the second-order scale. -/
theorem y_cubed_mul_L_sq_isLittleO_secondOrderScale :
    (fun n : Nat ↦ y n ^ 3 * L n ^ 2) =o[atTop]
      secondOrderScale := by
  have hzero : ∀ᶠ n : Nat in atTop,
      secondOrderScale n = 0 → y n ^ 3 * L n ^ 2 = 0 := by
    filter_upwards [eventually_secondOrderScale_pos] with n hscale hzero
    exact (hscale.ne' hzero).elim
  apply (isLittleO_iff_tendsto' hzero).mpr
  simpa only [bankPaperGuardCubicNormalizedCost] using
    bankPaperGuardCubicNormalizedCost_tendsto_zero

/-- The realization-independent guard majorant remains negligible after
multiplication by `yNat*L`, exactly the uniform factor needed for
`p ≤ yNat` at the strict `N/(pL)` scale. -/
theorem roughCanonicalAggregateGuardResidualMajorant_scaled_isLittleO :
    (fun n : Nat ↦
      (yNat n : Real) * L n *
        roughCanonicalAggregateGuardResidualMajorant n) =o[atTop]
      secondOrderScale := by
  have hconstant :
      (fun _n : Nat ↦ (2 : Real)) =O[atTop]
        (fun n : Nat ↦ (yNat n : Real) ^ 2) := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_bankBottom_six_le_yNat] with n hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2),
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (yNat n : Real))]
    have hyOne : (1 : Real) ≤ yNat n := by exact_mod_cast (show 1 ≤ yNat n by omega)
    nlinarith [sq_nonneg ((yNat n : Real) - 1)]
  have hcoefficientRaw := hconstant.add
    (bankPaperAnchorMarkerBudget_isBigO_yNat_sq.const_mul_left (4 : Real))
  have hcoefficient :
      (fun n : Nat ↦
        2 + 4 * (bankPaperAnchorMarkerBudget n : Real)) =O[atTop]
          (fun n : Nat ↦ (yNat n : Real) ^ 2) := by
    apply hcoefficientRaw.congr'
    · exact Eventually.of_forall fun _n ↦ rfl
    · exact Eventually.of_forall fun _n ↦ rfl
  have hySqRaw := bankPaperPrecharge_yNat_isBigO_y.mul
    bankPaperPrecharge_yNat_isBigO_y
  have hySq :
      (fun n : Nat ↦ (yNat n : Real) ^ 2) =O[atTop]
        (fun n : Nat ↦ y n ^ 2) := by
    apply hySqRaw.congr'
    · exact Eventually.of_forall fun _n ↦ by ring
    · exact Eventually.of_forall fun _n ↦ by ring
  have hcoefficientY := hcoefficient.trans hySq
  have hraw :=
    (((bankPaperPrecharge_yNat_isBigO_y.mul
        (isBigO_refl L atTop)).mul hcoefficientY).mul
      natLog_two_three_mul_isBigO_L)
  have hmajorant :
      (fun n : Nat ↦
        (yNat n : Real) * L n *
          roughCanonicalAggregateGuardResidualMajorant n) =O[atTop]
        (fun n : Nat ↦ y n ^ 3 * L n ^ 2) := by
    apply hraw.congr'
    · exact Eventually.of_forall fun n ↦ by
        unfold roughCanonicalAggregateGuardResidualMajorant
        ring
    · exact Eventually.of_forall fun _n ↦ by ring
  exact hmajorant.trans_isLittleO
    y_cubed_mul_L_sq_isLittleO_secondOrderScale

/-- Normalized limit form of the scaled guard-majorant estimate. -/
theorem roughCanonicalAggregateGuardResidualMajorant_scaled_tendsto_zero :
    Tendsto
      (fun n : Nat ↦
        ((yNat n : Real) * L n *
          roughCanonicalAggregateGuardResidualMajorant n) /
            secondOrderScale n)
      atTop (nhds 0) :=
  roughCanonicalAggregateGuardResidualMajorant_scaled_isLittleO.tendsto_div_nhds_zero

/-- Uniform strict-rate form of the preceding little-o estimate. -/
theorem eventually_roughCanonicalAggregateGuardResidualMajorant_le_strictScale
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∀ᶠ n : Nat in atTop, ∀ p : Nat, p.Prime → p ≤ yNat n →
      roughCanonicalAggregateGuardResidualMajorant n ≤
        epsilon * secondOrderScale n / ((p : Real) * L n) := by
  have hsmall :=
    roughCanonicalAggregateGuardResidualMajorant_scaled_tendsto_zero.eventually
      (eventually_lt_nhds hepsilon)
  filter_upwards [hsmall, eventually_secondOrderScale_pos,
    eventually_gt_atTop 1] with n hsmallN hscale hn
  intro p hp hpY
  have hpPos : (0 : Real) < p := by exact_mod_cast hp.pos
  have hL : 0 < L n := L_pos hn
  have hmajorant :
      0 ≤ roughCanonicalAggregateGuardResidualMajorant n :=
    roughCanonicalAggregateGuardResidualMajorant_nonneg n
  have hpYReal : (p : Real) ≤ yNat n := by exact_mod_cast hpY
  have hscaledLe :
      (p : Real) * L n * roughCanonicalAggregateGuardResidualMajorant n ≤
        (yNat n : Real) * L n *
          roughCanonicalAggregateGuardResidualMajorant n := by
    calc
      (p : Real) * L n *
          roughCanonicalAggregateGuardResidualMajorant n =
        (p : Real) *
          (L n * roughCanonicalAggregateGuardResidualMajorant n) := by ring
      _ ≤ (yNat n : Real) *
          (L n * roughCanonicalAggregateGuardResidualMajorant n) :=
        mul_le_mul_of_nonneg_right hpYReal
          (mul_nonneg hL.le hmajorant)
      _ = (yNat n : Real) * L n *
          roughCanonicalAggregateGuardResidualMajorant n := by ring
  have hratioLe :
      ((p : Real) * L n * roughCanonicalAggregateGuardResidualMajorant n) /
          secondOrderScale n ≤
        ((yNat n : Real) * L n *
          roughCanonicalAggregateGuardResidualMajorant n) /
            secondOrderScale n :=
    div_le_div_of_nonneg_right hscaledLe hscale.le
  have hscaled :
      (p : Real) * L n * roughCanonicalAggregateGuardResidualMajorant n <
        epsilon * secondOrderScale n := by
    exact (div_lt_iff₀ hscale).mp (hratioLe.trans_lt hsmallN)
  apply (le_div_iff₀ (mul_pos hpPos hL)).2
  calc
    roughCanonicalAggregateGuardResidualMajorant n * ((p : Real) * L n) =
        (p : Real) * L n * roughCanonicalAggregateGuardResidualMajorant n := by
      ring
    _ ≤ epsilon * secondOrderScale n := hscaled.le

/-! ## Literal aggregate nonsmooth row correction -/











/-- Exact row-first factorization of the aggregate correction. -/
theorem roughCanonicalAggregateRawRowCorrection_eq_density_mul_valuationSum
    (W n h K : Nat) (deltaStar alpha beta logScale : Real)
    (p : Nat) :
    roughCanonicalAggregateRawRowCorrection W n h K deltaStar
        alpha beta logScale p =
      ∑ label ∈ roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
        roughCanonicalRawCorrectionDensityAtLabel
            W n h K alpha beta logScale label *
          (∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real)) := by
  unfold roughCanonicalAggregateRawRowCorrection
  apply Finset.sum_congr rfl
  intro label _hlabel
  rw [Finset.mul_sum]

/-- All algebraic loss in the aggregate row correction is exactly the
outer triangle inequality.  The valuation census below will further reduce
the remaining analytic input to a uniform bound for the literal correction
density, not a sign convention. -/
theorem abs_roughCanonicalAggregateRawRowCorrection_le_rowwise
    (W n h K : Nat) (deltaStar alpha beta logScale : Real)
    (p : Nat) :
    abs (roughCanonicalAggregateRawRowCorrection W n h K deltaStar
      alpha beta logScale p) ≤
      ∑ label ∈ roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
        abs (roughCanonicalRawCorrectionDensityAtLabel
          W n h K alpha beta logScale label) *
          (∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real)) := by
  rw [roughCanonicalAggregateRawRowCorrection_eq_density_mul_valuationSum]
  calc
    abs (∑ label ∈
        roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
      roughCanonicalRawCorrectionDensityAtLabel
          W n h K alpha beta logScale label *
        (∑ a ∈ roughCanonicalBroadCorrectionPool
            W n h K (yNat n) label,
          (a.factorization p : Real))) ≤
      ∑ label ∈
          roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
        abs (roughCanonicalRawCorrectionDensityAtLabel
            W n h K alpha beta logScale label *
          (∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real))) :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ label ∈
          roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
        abs (roughCanonicalRawCorrectionDensityAtLabel
          W n h K alpha beta logScale label) *
          (∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real)) := by
      apply Finset.sum_congr rfl
      intro label _hlabel
      rw [abs_mul, abs_of_nonneg (show
        0 ≤ ∑ a ∈ roughCanonicalBroadCorrectionPool
            W n h K (yNat n) label,
          (a.factorization p : Real) by
        positivity)]

/-- The active correction pools are disjoint pieces of the broad lower
block.  Dropping head freedom and using the elementary Legendre prefix
bound gives a uniform `4n/p` envelope for their total valuation. -/
theorem sum_activeRawCorrectionPool_factorization_le_four_mul_div_prime
    (W n h K : Nat) (deltaStar : Real) {p : Nat} (hp : p.Prime) :
    (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
      ∑ a ∈ roughCanonicalBroadCorrectionPool
          W n h K (yNat n) label,
        (a.factorization p : Real)) ≤
      4 * (n : Real) / (p : Real) := by
  let broad := roughHeadFree W (roughBroadLowerBlock n h K)
  let active := roughCanonicalActiveRawCorrectionLabels n h K deltaStar
  let attained := completeRoughLabelSet (yNat n) broad
  let relevant := active.filter (fun label ↦ label ∈ attained)
  have hrelevantSubset : relevant ⊆ attained := by
    intro label hlabel
    exact (Finset.mem_filter.mp hlabel).2
  have hrestricted :
      (∑ label ∈ relevant,
        ∑ a ∈ completeRoughRowFiber (yNat n) broad label,
          (a.factorization p : Real)) =
        ∑ label ∈ active,
          ∑ a ∈ completeRoughRowFiber (yNat n) broad label,
            (a.factorization p : Real) := by
    apply Finset.sum_subset
    · exact Finset.filter_subset _ _
    · intro label hactive hnotRelevant
      have hnotAttained : label ∉ attained := by
        intro hattained
        exact hnotRelevant (Finset.mem_filter.mpr ⟨hactive, hattained⟩)
      have hempty : completeRoughRowFiber (yNat n) broad label = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hnonempty
        exact hnotAttained
          (mem_completeRoughLabelSet_iff_rowFiber_nonempty.mpr hnonempty)
      rw [hempty]
      simp
  have hactiveLeBroad :
      (∑ label ∈ active,
        ∑ a ∈ completeRoughRowFiber (yNat n) broad label,
          (a.factorization p : Real)) ≤
        ∑ a ∈ broad, (a.factorization p : Real) := by
    rw [← hrestricted]
    calc
      (∑ label ∈ relevant,
        ∑ a ∈ completeRoughRowFiber (yNat n) broad label,
          (a.factorization p : Real)) ≤
          ∑ label ∈ attained,
            ∑ a ∈ completeRoughRowFiber (yNat n) broad label,
              (a.factorization p : Real) :=
        Finset.sum_le_sum_of_subset_of_nonneg hrelevantSubset
          (fun label _ha _hnew ↦ by positivity)
      _ = ∑ a ∈ broad, (a.factorization p : Real) := by
        symm
        exact sum_eq_sum_completeRoughRowFibers (yNat n) broad
          (fun (a : Nat) ↦ (a.factorization p : Real))
  have hbroadSubset : broad ⊆ Finset.Icc 1 (2 * n) := by
    intro a ha
    have haBroad := (mem_roughHeadFree.mp ha).1
    have haIoc := Finset.mem_Ioc.mp haBroad
    exact Finset.mem_Icc.mpr ⟨by omega, haIoc.2.trans (Nat.sub_le _ _)⟩
  have hbroadPrefix :
      (∑ a ∈ broad, (a.factorization p : Real)) ≤
        ∑ a ∈ Finset.Icc 1 (2 * n),
          (a.factorization p : Real) :=
    Finset.sum_le_sum_of_subset_of_nonneg hbroadSubset
      (fun (a : Nat) _ha _hnew ↦ Nat.cast_nonneg (a.factorization p))
  calc
    (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
      ∑ a ∈ roughCanonicalBroadCorrectionPool
          W n h K (yNat n) label,
        (a.factorization p : Real)) =
        ∑ label ∈ active,
          ∑ a ∈ completeRoughRowFiber (yNat n) broad label,
            (a.factorization p : Real) := by
      rfl
    _ ≤ ∑ a ∈ broad, (a.factorization p : Real) := hactiveLeBroad
    _ ≤ ∑ a ∈ Finset.Icc 1 (2 * n),
          (a.factorization p : Real) := hbroadPrefix
    _ ≤ 2 * ((2 * n : Nat) : Real) / (p : Real) :=
      sum_factorization_Icc_cast_le_two_mul_div_prime hp
    _ = 4 * (n : Real) / (p : Real) := by
      push_cast
      ring

/-- A uniform absolute density bound reduces the full signed aggregate row
correction to the preceding global valuation envelope. -/
theorem abs_roughCanonicalAggregateRawRowCorrection_le_uniformDensity
    {W n h K p : Nat} {deltaStar alpha beta logScale densityBound : Real}
    (hp : p.Prime) (hdensityNonneg : 0 ≤ densityBound)
    (hdensity : ∀ label ∈
      roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
      abs (roughCanonicalRawCorrectionDensityAtLabel
        W n h K alpha beta logScale label) ≤ densityBound) :
    abs (roughCanonicalAggregateRawRowCorrection W n h K deltaStar
      alpha beta logScale p) ≤
        densityBound * (4 * (n : Real) / (p : Real)) := by
  calc
    abs (roughCanonicalAggregateRawRowCorrection W n h K deltaStar
      alpha beta logScale p) ≤
      ∑ label ∈ roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
        abs (roughCanonicalRawCorrectionDensityAtLabel
          W n h K alpha beta logScale label) *
          (∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real)) :=
      abs_roughCanonicalAggregateRawRowCorrection_le_rowwise
        W n h K deltaStar alpha beta logScale p
    _ ≤ ∑ label ∈
          roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
        densityBound *
          (∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real)) := by
      apply Finset.sum_le_sum
      intro label hlabel
      exact mul_le_mul_of_nonneg_right (hdensity label hlabel) (by positivity)
    _ = densityBound *
        (∑ label ∈
          roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
          ∑ a ∈ roughCanonicalBroadCorrectionPool
              W n h K (yNat n) label,
            (a.factorization p : Real)) := by
      rw [Finset.mul_sum]
    _ ≤ densityBound * (4 * (n : Real) / (p : Real)) :=
      mul_le_mul_of_nonneg_left
        (sum_activeRawCorrectionPool_factorization_le_four_mul_div_prime
          W n h K deltaStar hp) hdensityNonneg

/-- At the literal `C/(4L²)` density scale, the aggregate correction has
the strict paper rate `C*N/(pL)` exactly, with no asymptotic algebra left. -/
theorem abs_roughCanonicalAggregateRawRowCorrection_le_strictScale_of_density
    {W n h K p : Nat} {deltaStar alpha beta densityConstant : Real}
    (hn : 1 < n) (hp : p.Prime) (hdensityConstant : 0 ≤ densityConstant)
    (hdensity : ∀ label ∈
      roughCanonicalActiveRawCorrectionLabels n h K deltaStar,
      abs (roughCanonicalRawCorrectionDensityAtLabel
        W n h K alpha beta (L n) label) ≤
          densityConstant / (4 * L n ^ 2)) :
    abs (roughCanonicalAggregateRawRowCorrection W n h K deltaStar
      alpha beta (L n) p) ≤
        densityConstant * secondOrderScale n / ((p : Real) * L n) := by
  have hL : 0 < L n := L_pos hn
  have hpReal : (0 : Real) < p := by exact_mod_cast hp.pos
  have hdensityBoundNonneg :
      0 ≤ densityConstant / (4 * L n ^ 2) := by positivity
  have hfinite :=
    abs_roughCanonicalAggregateRawRowCorrection_le_uniformDensity hp
      hdensityBoundNonneg hdensity
  calc
    abs (roughCanonicalAggregateRawRowCorrection W n h K deltaStar
      alpha beta (L n) p) ≤
        (densityConstant / (4 * L n ^ 2)) *
          (4 * (n : Real) / (p : Real)) := hfinite
    _ = densityConstant * secondOrderScale n / ((p : Real) * L n) := by
      unfold secondOrderScale
      rw [show Real.log (n : Real) = L n by rfl]
      field_simp [hL.ne', hpReal.ne']

/-! ## Exact final sign ledger and quantitative reduction -/





/-- Four-term triangle inequality with the paper's signs left visible. -/
theorem abs_roughCanonicalCompleteSignedResidual_le
    (rawResidual signedExceptional rowCorrection aggregateGuard : Real) :
    abs (roughCanonicalCompleteSignedResidual rawResidual signedExceptional
      rowCorrection aggregateGuard) <=
      abs rawResidual + abs signedExceptional + abs rowCorrection +
        abs aggregateGuard := by
  unfold roughCanonicalCompleteSignedResidual
  have houter := abs_add_le
    (rawResidual - signedExceptional - rowCorrection) aggregateGuard
  have hrow := abs_sub (rawResidual - signedExceptional) rowCorrection
  have hexceptional := abs_sub rawResidual signedExceptional
  calc
    abs (rawResidual - signedExceptional - rowCorrection + aggregateGuard) ≤
        abs (rawResidual - signedExceptional - rowCorrection) +
          abs aggregateGuard :=
      houter
    _ ≤ (abs (rawResidual - signedExceptional) + abs rowCorrection) +
          abs aggregateGuard :=
      add_le_add hrow le_rfl
    _ ≤ ((abs rawResidual + abs signedExceptional) + abs rowCorrection) +
          abs aggregateGuard :=
      add_le_add (add_le_add hexceptional le_rfl) le_rfl

















/-- At density scale `C/(4L²)`, the named uniform-density input implies the
strict aggregate correction rate `C*N/(pL)`. -/
theorem roughCanonicalAggregateRawRowCorrectionBound_strictScale_of_uniformDensity
    {W n h K p : Nat} {deltaStar alpha beta densityConstant : Real}
    (hn : 1 < n) (hp : p.Prime) (hdensityConstant : 0 ≤ densityConstant)
    (hdensity : RoughCanonicalUniformRawRowCorrectionDensityBound
      W n h K deltaStar alpha beta (L n)
        (densityConstant / (4 * L n ^ 2))) :
    RoughCanonicalAggregateRawRowCorrectionBound W n h K deltaStar
      alpha beta (L n) p
        (densityConstant * secondOrderScale n / ((p : Real) * L n)) := by
  exact abs_roughCanonicalAggregateRawRowCorrection_le_strictScale_of_density
    hn hp hdensityConstant hdensity

/-- The literal paper raw weight gives an eventual strict-rate guard bound,
uniformly over every realization, guard certificate, cutoff, row parameter,
and medium prime.  The only numerical premises are feasibility of the two
raw levels. -/
theorem eventually_roughCanonicalAggregateGuardResidualBound
    {c epsilon : Real} (hc : 0 < c) (hepsilon : 0 < epsilon)
    (depth W : Nat) (hTwoW : 2 ≤ W)
    (hPrefix : 2 * depth + 1 ≤ W) :
    ∀ᶠ n : Nat in atTop,
      ∀ (R : BankPaperRealization n
          (upperEndpoint n (upperTailLength c n)))
        (left right : Nat → Nat) (changed : Finset Nat)
        (certificate : GuardedCentralAnchorCertificate c depth n
          left right changed)
        (deltaStar alpha beta : Real) (K p : Nat),
      (0 ≤ alpha ∧ alpha ≤ 1) →
      (0 ≤ beta / L n ∧ beta / L n ≤ 1) →
      p.Prime → W < p → p ≤ yNat n →
      RoughCanonicalAggregateGuardResidualBound R certificate deltaStar K
        (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
          alpha beta (L n)) p
        (epsilon * secondOrderScale n / ((p : Real) * L n)) := by
  filter_upwards [eventually_upperTailLength_le hc,
    eventually_yNat_lt_centralAnchorCutoff depth,
    eventually_roughCanonicalAggregateGuardResidualMajorant_le_strictScale
      hepsilon]
      with n htail hyCutoff hstrict
  intro R left right changed certificate deltaStar alpha beta K p
    halpha hbeta hp hWp hpY
  have hweight : ∀ a ∈
      roughRawCandidateSet n (upperTailLength c n) K,
      0 ≤ roughHeadCompatibleRawWeight W n (upperTailLength c n) K
          alpha beta (L n) a ∧
        roughHeadCompatibleRawWeight W n (upperTailLength c n) K
          alpha beta (L n) a ≤ 1 := by
    intro a _ha
    exact roughHeadCompatibleRawWeight_mem_unitInterval halpha hbeta a
  exact (abs_roughCanonicalAggregateGuardResidual_le_majorant
    R certificate deltaStar
      (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
        alpha beta (L n))
      hweight hTwoW hPrefix hWp hpY hyCutoff hp
      (upperEndpoint_le_three_mul htail)).trans
    (hstrict p hp hpY)

/-- Combining the four component estimates gives the strict residual rate
with the sum of their constants. -/
theorem abs_roughCanonicalCompleteSignedResidual_le_scale
    {scale C_raw C_exceptional C_row C_guard : Real}
    {rawResidual signedExceptional rowCorrection aggregateGuard : Real}
    (_hscale : 0 <= scale)
    (hraw : abs rawResidual <= C_raw * scale)
    (hexceptional : abs signedExceptional <= C_exceptional * scale)
    (hrow : abs rowCorrection <= C_row * scale)
    (hguard : abs aggregateGuard <= C_guard * scale) :
    abs (roughCanonicalCompleteSignedResidual rawResidual signedExceptional
      rowCorrection aggregateGuard) <=
        (C_raw + C_exceptional + C_row + C_guard) * scale := by
  calc
    abs (roughCanonicalCompleteSignedResidual rawResidual signedExceptional
        rowCorrection aggregateGuard) <=
      abs rawResidual + abs signedExceptional + abs rowCorrection +
        abs aggregateGuard :=
      abs_roughCanonicalCompleteSignedResidual_le _ _ _ _
    _ <= C_raw * scale + C_exceptional * scale + C_row * scale +
        C_guard * scale := by linarith
    _ = (C_raw + C_exceptional + C_row + C_guard) * scale := by ring

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedResidualSelectorIdentification -/
section


/-!
# Exact selector identification for the four-term signed rough residual

The quantitative signed-residual file defines the four scalar terms and
proves their bounds, while the selector handoff defines the literal
target-minus-selector valuation deficit.  This file isolates the finite
identity still needed to connect them.

There are two independent finite ledgers:

* the target ledger expands the charged selector target as the raw upper
  valuation, less fixed exceptional factors and the bank base, with
  exceptional donors restored;
* the selector ledger expands the concrete guarded source as the raw lower
  valuation, less exceptional and nonexceptional deleted coordinates, plus
  the aggregate row correction.

The target ledger is proved below in the medium-prime range from the existing
charge divisibility.  The selector ledger remains a named source-level input:
the current implementation uses guarded postcharge corrections, whereas the
available aggregate correction scalar is defined using raw rows and raw
broad pools, and no global valuation reindexing theorem identifies them.

Once the two ledgers are available, the exact four signs follow by ring
algebra.  A final transport theorem records the additional, already-defined
valuation moment introduced by structured smooth placement.  Thus the
remaining gap is localized without assuming the desired final equality.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit

noncomputable section

namespace BankPaperRealization

/-! ## Concrete raw and source ledgers -/







/-! ## Exact reduction of the source ledger -/





/-- After exceptional raw rows and nonexceptional guard deletions are
removed, the remaining raw mass is exactly the mass on surviving
nonexceptional guarded candidates.  This is the complete set-theoretic
reindex behind the first three source-ledger terms. -/
theorem sum_raw_sub_exceptional_sub_nonexceptionalDeleted_eq_guardedNonexceptional
    {c : Real} {depth n h K : Nat} {left right : Nat -> Nat}
    {changed : Finset Nat}
    (R : BankPaperRealization n (upperEndpoint n h))
    (certificate : GuardedCentralAnchorCertificate c depth n
      left right changed)
    (deltaStar : Real) (weight : Nat -> Real) :
    (∑ a ∈ roughRawCandidateSet n h K, weight a) -
        (∑ a ∈ roughCanonicalExceptionalRawLowerSet n h K deltaStar,
          weight a) -
        (∑ a ∈ R.roughCanonicalNonexceptionalGuardDeletedSet certificate
          deltaStar K, weight a) =
      ∑ a ∈ R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
        deltaStar K, weight a := by
  classical
  let nonexceptionalRaw :=
    (roughRawCandidateSet n h K).filter fun a =>
      ¬ RoughCanonicalExceptionalLabel n deltaStar
        (completeRoughLabel (yNat n) a)
  have hexceptionalDisjoint :
      Disjoint
        (roughCanonicalExceptionalRawLowerSet n h K deltaStar)
        nonexceptionalRaw := by
    rw [Finset.disjoint_left]
    intro a haExceptional haNonexceptional
    have haExceptional' :=
      (mem_roughCanonicalExceptionalRawLowerSet.mp haExceptional).2
    have haNonexceptional' := (Finset.mem_filter.mp haNonexceptional).2
    exact haNonexceptional' haExceptional'
  have hexceptionalUnion :
      roughCanonicalExceptionalRawLowerSet n h K deltaStar ∪
          nonexceptionalRaw =
        roughRawCandidateSet n h K := by
    ext a
    simp only [roughCanonicalExceptionalRawLowerSet, nonexceptionalRaw,
      Finset.mem_union, Finset.mem_filter]
    by_cases hlabel :
        RoughCanonicalExceptionalLabel n deltaStar
          (completeRoughLabel (yNat n) a) <;>
      simp_all
  have hguardedDeletedDisjoint :
      Disjoint
        (R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
          deltaStar K)
        (R.roughCanonicalNonexceptionalGuardDeletedSet certificate
          deltaStar K) := by
    rw [Finset.disjoint_left]
    intro a haGuarded haDeleted
    have haGuarded' :=
      (R.mem_roughCanonicalNonexceptionalGuardedCandidateSet
        certificate deltaStar).1 haGuarded
    have haDeleted' :=
      (R.mem_roughCanonicalNonexceptionalGuardDeletedSet
        certificate deltaStar).1 haDeleted
    exact
      (Finset.disjoint_left.mp
        (R.roughCanonicalGuardedCandidateSet_disjoint_guardSet
          certificate deltaStar K))
        haGuarded'.1 haDeleted'.2.1
  have hguardedDeletedUnion :
      R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
            deltaStar K ∪
          R.roughCanonicalNonexceptionalGuardDeletedSet certificate
            deltaStar K =
        nonexceptionalRaw := by
    ext a
    simp only [roughCanonicalNonexceptionalGuardedCandidateSet,
      roughCanonicalGuardedCandidateSet,
      roughCanonicalNonexceptionalGuardDeletedSet, nonexceptionalRaw,
      Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_inter]
    by_cases hguard :
        a ∈ R.roughCanonicalGuardSet certificate deltaStar <;>
      simp_all
  have hrawSum :
      (∑ a ∈ roughRawCandidateSet n h K, weight a) =
        (∑ a ∈ roughCanonicalExceptionalRawLowerSet n h K deltaStar,
          weight a) +
        ∑ a ∈ nonexceptionalRaw, weight a := by
    rw [← Finset.sum_union hexceptionalDisjoint, hexceptionalUnion]
  have hnonexceptionalSum :
      (∑ a ∈ nonexceptionalRaw, weight a) =
        (∑ a ∈ R.roughCanonicalNonexceptionalGuardedCandidateSet
          certificate deltaStar K, weight a) +
        ∑ a ∈ R.roughCanonicalNonexceptionalGuardDeletedSet certificate
          deltaStar K, weight a := by
    rw [← Finset.sum_union hguardedDeletedDisjoint,
      hguardedDeletedUnion]
  rw [hrawSum, hnonexceptionalSum]
  ring









/-! ## What the guarded postcharge correction actually contributes -/

/-- A constant-pool correction against an arbitrary scalar weight contributes
the original weighted sum plus the correction density times the pool's
weighted sum.  Unlike the unweighted target theorem, this needs no
nonemptiness assumption. -/
theorem sum_bankPaperConstantPoolCorrection_mul_eq
    (row pool : Finset Nat) (x : Nat -> Real) (target : Real)
    (weight : Nat -> Real) (hpool : pool ⊆ row) :
    (∑ a ∈ row,
        bankPaperConstantPoolCorrection row pool x target a * weight a) =
      (∑ a ∈ row, x a * weight a) +
        bankPaperConstantPoolCorrectionDensity row pool x target *
          ∑ a ∈ pool, weight a := by
  classical
  have hfilter :
      row.filter (fun a => a ∈ pool) = pool := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · exact fun ha => ha.2
    · exact fun ha => ⟨hpool ha, ha⟩
  calc
    (∑ a ∈ row,
        bankPaperConstantPoolCorrection row pool x target a * weight a) =
        ∑ a ∈ row,
          (x a * weight a +
            if a ∈ pool then
              bankPaperConstantPoolCorrectionDensity row pool x target *
                weight a
            else 0) := by
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases haPool : a ∈ pool
      · simp [bankPaperConstantPoolCorrection, haPool, add_mul]
      · simp [bankPaperConstantPoolCorrection, haPool]
    _ = (∑ a ∈ row, x a * weight a) +
        ∑ a ∈ row,
          if a ∈ pool then
            bankPaperConstantPoolCorrectionDensity row pool x target *
              weight a
          else 0 := by
      rw [Finset.sum_add_distrib]
    _ = (∑ a ∈ row, x a * weight a) +
        ∑ a ∈ pool,
          bankPaperConstantPoolCorrectionDensity row pool x target *
            weight a := by
      apply congrArg
        (fun z : Real => (∑ a ∈ row, x a * weight a) + z)
      rw [← Finset.sum_filter, hfilter]
    _ = (∑ a ∈ row, x a * weight a) +
        bankPaperConstantPoolCorrectionDensity row pool x target *
          ∑ a ∈ pool, weight a := by
      rw [Finset.mul_sum]



/-- The valuation contribution of one actual guarded corrected row. -/
theorem sum_guardedPostchargeRowCorrectedWeight_mul_factorization_eq
    {c : Real} {depth n W K label p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real) :
    (∑ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
      R.roughCanonicalGuardedPostchargeRowCorrectedWeight certificate
          deltaStar W K label alpha beta ell a *
        (a.factorization p : Real)) =
      (∑ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
        roughHeadCompatibleRawWeight W n (upperTailLength c n) K
            alpha beta ell a * (a.factorization p : Real)) +
      R.roughCanonicalGuardedPostchargeCorrectionDensity certificate
          deltaStar W K label alpha beta ell *
        ∑ a ∈ R.roughCanonicalGuardedBroadCorrectionPool certificate
            deltaStar W K label,
          (a.factorization p : Real) := by
  simpa only [roughCanonicalGuardedPostchargeRowCorrectedWeight,
    roughCanonicalGuardedPostchargeCorrectionDensity] using
    (sum_bankPaperConstantPoolCorrection_mul_eq
      (R.roughCanonicalGuardedRow certificate deltaStar K label)
      (R.roughCanonicalGuardedBroadCorrectionPool certificate deltaStar
        W K label)
      (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
        alpha beta ell)
      (R.roughCanonicalPostchargeRowTarget deltaStar label)
      (fun a => (a.factorization p : Real))
      (R.roughCanonicalGuardedBroadCorrectionPool_subset_guardedRow
        certificate deltaStar W K label))







/-! ## The charged target ledger is already derivable -/





/-! ## Four-term identification and structured transport -/



/-- Without assuming the disputed guarded-to-raw reindex, the literal
selector deficit is the four-term paper residual minus one explicit finite
source-correction defect.  This is the unconditional exact replacement for
the preceding conditional identity. -/
theorem bankPaperCanonicalSelectorValuationDeficit_eq_completeSignedResidual_sub_sourceDefect
    {c : Real} {depth n W K : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (selector : Nat -> Real) (p : Nat)
    (htarget : BankPaperCanonicalSignedResidualTargetLedger
      R certificate deltaStar p) :
    bankPaperCanonicalSelectorValuationDeficit R certificate
        (R.paperFixedExceptionalFactors deltaStar)
        (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
        selector p =
      roughCanonicalCompleteSignedResidual
          (roughCanonicalRawSignedValuationResidual n
            (upperTailLength c n) K
            (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
              alpha beta ell) p)
          (roughCanonicalSignedExceptionalResidual n
            (upperTailLength c n) K deltaStar
            (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
              alpha beta ell) p)
          (roughCanonicalAggregateRawRowCorrection W n
            (upperTailLength c n) K deltaStar alpha beta ell p)
          (R.roughCanonicalAggregateGuardResidual certificate deltaStar K
            (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
              alpha beta ell) p) -
        roughCanonicalSourceRawCorrectionValuationDefect
          (W := W) (K := K)
          R certificate deltaStar alpha beta ell selector p := by
  have hbase :=
    sum_raw_sub_exceptional_sub_nonexceptionalDeleted_eq_guardedNonexceptional
      (n := n) (h := upperTailLength c n) (K := K)
      R certificate deltaStar
        (fun a =>
          roughHeadCompatibleRawWeight W n (upperTailLength c n) K
              alpha beta ell a * (a.factorization p : Real))
  unfold BankPaperCanonicalSignedResidualTargetLedger at htarget
  unfold bankPaperCanonicalSelectorValuationDeficit
  unfold roughCanonicalCompleteSignedResidual
  unfold roughCanonicalRawSignedValuationResidual
  unfold roughCanonicalSignedExceptionalResidual
  unfold roughCanonicalAggregateGuardResidual
  unfold roughCanonicalSourceRawCorrectionValuationDefect
  unfold roughCanonicalSourceValuationCorrectionMoment
  rw [htarget]
  linarith only [hbase]





/-- Unconditional structured-placement transport with the exact source
defect kept visible. -/
theorem bankPaperCanonicalStructuredPreSelector_deficit_eq_completeSignedResidual_sub_sourceDefect_sub_moment
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar betaProt alpha beta ell : Real)
    (baseSelector : Nat -> Real)
    (activeSeed : B.sampleData.Sample -> Real)
    (p : Nat)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar K 1)
    (htarget : BankPaperCanonicalSignedResidualTargetLedger
      R certificate deltaStar p) :
    bankPaperCanonicalSelectorValuationDeficit R certificate
        (R.paperFixedExceptionalFactors deltaStar)
        (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
        (bankPaperCanonicalGuardedStructuredAdditivePlacementSelector
          (K := K) B R certificate deltaStar betaProt
            baseSelector activeSeed) p =
      roughCanonicalCompleteSignedResidual
          (roughCanonicalRawSignedValuationResidual B.sampleData.n
            (upperTailLength c B.sampleData.n) K
            (roughHeadCompatibleRawWeight B.sampleData.W B.sampleData.n
              (upperTailLength c B.sampleData.n) K alpha beta ell) p)
          (roughCanonicalSignedExceptionalResidual B.sampleData.n
            (upperTailLength c B.sampleData.n) K deltaStar
            (roughHeadCompatibleRawWeight B.sampleData.W B.sampleData.n
              (upperTailLength c B.sampleData.n) K alpha beta ell) p)
          (roughCanonicalAggregateRawRowCorrection B.sampleData.W
            B.sampleData.n (upperTailLength c B.sampleData.n) K
              deltaStar alpha beta ell p)
          (R.roughCanonicalAggregateGuardResidual certificate deltaStar K
            (roughHeadCompatibleRawWeight B.sampleData.W B.sampleData.n
              (upperTailLength c B.sampleData.n) K alpha beta ell) p) -
        roughCanonicalSourceRawCorrectionValuationDefect
          (W := B.sampleData.W) (K := K)
          R certificate deltaStar alpha beta ell baseSelector p -
        bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment
          (K := K) B R certificate deltaStar betaProt
            baseSelector activeSeed p := by
  rw [
    bankPaperCanonicalSelectorValuationDeficit_structuredAdditivePlacement_eq_sub_moment
      B R certificate (R.paperFixedExceptionalFactors deltaStar)
        baseSelector activeSeed hactiveSmooth p,
    bankPaperCanonicalSelectorValuationDeficit_eq_completeSignedResidual_sub_sourceDefect
      (W := B.sampleData.W) (K := K)
      R certificate deltaStar alpha beta ell baseSelector p htarget]



/-! ## The literal Post-Hfit pre-selector -/



























end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalRawRowCorrectionRateClosure -/
section


/-!
# Paper-rate closure for the raw nonsmooth row correction

The signed residual ledger isolates a uniform bound for the literal raw
row-correction density.  That bound is not an additional analytic input.
The sharp row theorem gives a numerator

`O_W((n / label) / L^2 + 1)`,

while the raw broad-pool theorem gives a denominator bounded below by a
fixed positive multiple of `n / label`.  On active nonexceptional rows the
same real cutoff in the definition of the row implies, uniformly,
`L^2 <= n / label`; hence the endpoint `+1` is absorbed.

This file records that conversion and then invokes the global valuation
census already proved in `BankPaperCanonicalSignedGuardResidual`.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization



theorem roughCanonicalUniformRawRowCorrectionDensityConstant_nonneg
    (W K0 : Nat) {c beta : Real} (hc : 0 < c) :
    0 <= roughCanonicalUniformRawRowCorrectionDensityConstant
      W K0 c beta := by
  unfold roughCanonicalUniformRawRowCorrectionDensityConstant
  exact div_nonneg
    (mul_nonneg (by norm_num)
      (roughCanonicalSharpUnifiedRowScaleConstant_nonneg
        W K0 (beta := beta) hc))
    (roughCanonicalRawBroadPoolDensity_pos W).le







/-- The pointwise closure above and the already proved valuation census give
the complete aggregate raw correction at the strict paper rate, uniformly
over all medium primes. -/
theorem eventually_roughCanonicalAggregateRawRowCorrectionBound_strictScale
    (W K0 : Nat) {c beta deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar) :
    ∀ᶠ n : Nat in atTop, forall p : Nat,
      p.Prime ->
      RoughCanonicalAggregateRawRowCorrectionBound
        W n (upperTailLength c n) (K0 + 1) deltaStar
        (roughHeadBalancedAlpha W n (upperTailLength c n)
          (K0 + 1) beta (L n))
        beta (L n) p
        (roughCanonicalUniformRawRowCorrectionDensityConstant W K0 c beta *
          secondOrderScale n / ((p : Real) * L n)) := by
  have hdensity :=
    eventually_roughCanonicalUniformRawRowCorrectionDensityBound
      W K0 (beta := beta) hc hdelta
  have hconstant :=
    roughCanonicalUniformRawRowCorrectionDensityConstant_nonneg
      W K0 (beta := beta) hc
  filter_upwards [eventually_gt_atTop 1, hdensity]
      with n hn hdensityN
  intro p hp
  exact
    roughCanonicalAggregateRawRowCorrectionBound_strictScale_of_uniformDensity
      hn hp hconstant hdensityN

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalCoreFirst -/
section


/-!
# Core-first cancellation for the signed exceptional residual

The exceptional term in Section 9 cannot be estimated by separating its
positive and negative halves.  The paper first fixes the complete smooth
core `b`, sums all physical rough pieces with that core, and only then takes
absolute values.  This file makes that order of summation literal.

The first part is completely finite.  It partitions both halves of
`roughCanonicalSignedExceptionalResidual` by `completeSmoothPart (yNat n)`,
transfers every low-prime valuation to that smooth part, and reindexes both
halves over one common positive prefix.  Thus the sign in each core is the
actual upper cardinality minus the actual weighted lower mass.

The second part records the elementary fixed-head cancellation used on the
leading term.  Its periodic coefficient has uniformly bounded partial sums;
finite Abel summation therefore bounds it against every sequence with the
paper's prime-power-by-prime-power variation estimate.  No rough-counting
asymptotic is used in these arguments.

The last part isolates the one genuinely new analytic input: the signed
four-to-five-prime chamber expansion for a fixed smooth core, before any
valuation sum or triangle inequality.  All subsequent core, valuation, and
endpoint ledgers are finite consequences of that expansion.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale
open Erdos390.Full.LocalFugacityBounds

noncomputable section

namespace BankPaperRealization

/-! ## The literal common smooth-core partition -/































/-! ## The fixed-head periodic coefficient -/

















/-! ## Finite Abel cancellation -/











/-! ## Prime-power expansion of the periodic leading ledger -/









/-! ## Elementary valuation ledgers for the analytic remainders -/









/-! ## The isolated four-to-five chamber input -/















/-! ## Endpoint absorption at the strict paper scale -/





/-- The cutoff endpoint allowance `X0*L^2/n` tends to zero for every fixed
`deltaStar<1`. -/
theorem roughCanonicalExceptionalEndpointRatio_tendsto_zero
    {deltaStar : Real} (hdeltaUpper : deltaStar < 1) :
    Tendsto (roughCanonicalExceptionalEndpointRatio deltaStar)
      atTop (nhds 0) := by
  have hexponent : 0 < 1 - deltaStar := sub_pos.mpr hdeltaUpper
  have hrealMain : Tendsto
      (fun x : Real => Real.log x ^ (2 : Real) /
        x ^ (1 - deltaStar)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (2 : Real) hexponent).tendsto_div_nhds_zero
  have hmain : Tendsto
      (fun n : Nat => L n ^ 2 / (n : Real) ^ (1 - deltaStar))
      atTop (nhds 0) := by
    simpa [Function.comp_def, L, Real.rpow_natCast] using
      hrealMain.comp tendsto_natCast_atTop_atTop
  have hrealEndpoint : Tendsto
      (fun x : Real => Real.log x ^ (2 : Real) / x ^ (1 : Real))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (2 : Real)
      (by norm_num : (0 : Real) < 1)).tendsto_div_nhds_zero
  have hendpoint : Tendsto
      (fun n : Nat => L n ^ 2 / (n : Real)) atTop (nhds 0) := by
    simpa [Function.comp_def, L, Real.rpow_natCast, Real.rpow_one] using
      hrealEndpoint.comp tendsto_natCast_atTop_atTop
  have hmodel : Tendsto
      (fun n : Nat => ((n : Real) ^ deltaStar + 1) * L n ^ 2 /
        (n : Real)) atTop (nhds 0) := by
    have hadd := hmain.add hendpoint
    have heq :
        (fun n : Nat =>
            L n ^ 2 / (n : Real) ^ (1 - deltaStar) +
              L n ^ 2 / (n : Real)) =ᶠ[atTop]
          (fun n : Nat =>
            ((n : Real) ^ deltaStar + 1) * L n ^ 2 / (n : Real)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
      have hpowPos : (0 : Real) < (n : Real) ^ (1 - deltaStar) :=
        Real.rpow_pos_of_pos hnReal _
      have hpow :
          (n : Real) ^ deltaStar * (n : Real) ^ (1 - deltaStar) =
            (n : Real) := by
        rw [← Real.rpow_add hnReal]
        ring_nf
        exact Real.rpow_one _
      have hquot :
          (n : Real) ^ deltaStar / (n : Real) =
            1 / (n : Real) ^ (1 - deltaStar) := by
        calc
          (n : Real) ^ deltaStar / (n : Real) =
              ((n : Real) ^ deltaStar * (n : Real) ^ (1 - deltaStar)) /
                ((n : Real) * (n : Real) ^ (1 - deltaStar)) := by
            field_simp [hnReal.ne', hpowPos.ne']
          _ = (n : Real) /
                ((n : Real) * (n : Real) ^ (1 - deltaStar)) := by rw [hpow]
          _ = 1 / (n : Real) ^ (1 - deltaStar) := by
            field_simp [hnReal.ne', hpowPos.ne']
      calc
        L n ^ 2 / (n : Real) ^ (1 - deltaStar) +
            L n ^ 2 / (n : Real) =
          ((n : Real) ^ deltaStar / (n : Real)) * L n ^ 2 +
            L n ^ 2 / (n : Real) := by rw [hquot]; ring
        _ = ((n : Real) ^ deltaStar + 1) * L n ^ 2 /
            (n : Real) := by ring
    simpa using hadd.congr' heq
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold roughCanonicalExceptionalEndpointRatio
    positivity
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hnReal : (0 : Real) < (n : Real) := by positivity
    have hcut := tangentPaperExceptionalCutoff_cast_lt_add_one
      deltaStar n
    unfold roughCanonicalExceptionalEndpointRatio
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcut.le (sq_nonneg (L n))) hnReal.le
  · exact hmodel

/-- Eventually every exceptional endpoint `+1` is absorbed by
`n/L^2`. -/
theorem eventually_tangentPaperExceptionalCutoff_le_self_div_L_sq
    {deltaStar : Real} (hdeltaUpper : deltaStar < 1) :
    ∀ᶠ n : Nat in atTop,
      (tangentPaperExceptionalCutoff deltaStar n : Real) ≤
        (n : Real) / L n ^ 2 := by
  have hratio : ∀ᶠ n : Nat in atTop,
      roughCanonicalExceptionalEndpointRatio deltaStar n ≤ 1 :=
    (roughCanonicalExceptionalEndpointRatio_tendsto_zero hdeltaUpper).eventually
      (eventually_le_nhds (by norm_num : (0 : Real) < 1))
  filter_upwards [hratio, eventually_gt_atTop 1] with n hnRatio hn
  have hnReal : (0 : Real) < (n : Real) := by positivity
  have hL : 0 < L n := L_pos hn
  unfold roughCanonicalExceptionalEndpointRatio at hnRatio
  have hproduct :
      (tangentPaperExceptionalCutoff deltaStar n : Real) * L n ^ 2 ≤
        (n : Real) := by
    have hratioProduct := (div_le_iff₀ hnReal).mp hnRatio
    simpa only [one_mul] using hratioProduct
  exact (le_div_iff₀ (sq_pos_of_pos hL)).2 hproduct

/-! ## Uniform paper-scale packaging -/





/-- The constant is nonnegative under the natural positivity hypotheses. -/
theorem roughCanonicalSignedExceptionalCoreBoundConstant_nonneg
    {W : Nat} {c deltaStar deepConstant cutoffConstant
      variationConstant : Real}
    (hc : 0 ≤ c) (hdelta : 0 ≤ deltaStar)
    (hdeep : 0 ≤ deepConstant) (hcutoff : 0 ≤ cutoffConstant)
    (hvariation : 0 ≤ variationConstant) :
    0 ≤ roughCanonicalSignedExceptionalCoreBoundConstant W c deltaStar
      deepConstant cutoffConstant variationConstant := by
  unfold roughCanonicalSignedExceptionalCoreBoundConstant
  have hhead : 0 ≤
      (roughHeadModulus W : Real) / roughHeadDensity W := by
    exact div_nonneg (Nat.cast_nonneg _) (roughHeadDensity_pos W).le
  positivity



end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveRoughChamberReduction -/
section


/-!
# Finite reduction for the four-to-five rough chamber

The rough-number lemma used in the bank argument is proved in the paper by
first counting ordered tuples of large primes and only afterwards passing to
ordinary integers.  This file formalizes that finite passage independently of
the analytic prime-number-theorem input.

For a natural interval `(A,B]`, the definitions below record

* integers all of whose prime factors exceed `y`;
* their layers with exactly `j` prime factors, counted with multiplicity;
* ordered prime-factor lists, represented canonically by the distinct
  permutations of `primeFactorsList`;
* the repeated-prime exceptional set.

If `B < (y+1)^5`, every rough integer in the interval lies in one of the four
layers `1 ≤ j ≤ 4`.  On the squarefree part the ordered multiplicity is
exactly `j!`; on the nonsquarefree part its deficit is bounded by `j!`.
Consequently the ordinary rough count differs from the factorially weighted
ordered count by at most the number of repeated-prime integers.  The latter is
at most `B/y`, by exact multiple counting and the elementary reciprocal-square
tail estimate.

Thus the only analytic input left by this module is an estimate for
`fourFiveOrderedPrimeMixture`.  No PNT statement, asymptotic assumption, or
unproved declaration occurs here.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

namespace BankPaperRealization

noncomputable section

/-! ## Rough intervals and their Omega-layers -/

















/-- The two possible orders of filtering by Omega and nonsquarefreeness give
the same repeated layer. -/
theorem fourFiveRoughRepeatedOmegaLayer_eq_filter_not_squarefree
    (j y A B : Nat) :
    fourFiveRoughRepeatedOmegaLayer j y A B =
      (fourFiveRoughOmegaLayer j y A B).filter
        (fun r => ¬Squarefree r) := by
  ext r
  simp only [mem_fourFiveRoughRepeatedOmegaLayer,
    mem_fourFiveRoughRepeatedInterval, Finset.mem_filter,
    mem_fourFiveRoughOmegaLayer]
  tauto

/-- Five large prime factors already force size at least `(y+1)^5`.
Therefore the paper's endpoint condition leaves only the layers `1,...,4`. -/
theorem fourFiveRough_cardFactors_le_four
    {y A B r : Nat} (hr : r ∈ fourFiveRoughInterval y A B)
    (hB : B < (y + 1) ^ 5) :
    ArithmeticFunction.cardFactors r ≤ 4 := by
  have hrData := mem_fourFiveRoughInterval.mp hr
  have hrPos : 0 < r := by omega
  have hfactorLower :
      (y + 1) ^ r.primeFactorsList.length ≤
        r.primeFactorsList.prod :=
    List.pow_card_le_prod r.primeFactorsList (y + 1) (by
      intro q hq
      have := hrData.2.2 q hq
      omega)
  rw [Nat.prod_primeFactorsList hrPos.ne'] at hfactorLower
  by_contra hnot
  have hfive : 5 ≤ r.primeFactorsList.length := by
    rw [ArithmeticFunction.cardFactors_apply] at hnot
    omega
  have hpow : (y + 1) ^ 5 ≤ (y + 1) ^ r.primeFactorsList.length :=
    Nat.pow_le_pow_right (by omega) hfive
  omega

/-- The rough interval is exactly the union of its first four Omega-layers
under the paper's power separation. -/
theorem fourFiveRoughInterval_eq_biUnion_omegaLayers
    {y A B : Nat} (hA : 1 ≤ A) (hB : B < (y + 1) ^ 5) :
    fourFiveRoughInterval y A B =
      (Finset.Icc 1 4).biUnion
        (fun j => fourFiveRoughOmegaLayer j y A B) := by
  ext r
  constructor
  · intro hr
    have hrData := mem_fourFiveRoughInterval.mp hr
    have homegaPos : 0 < ArithmeticFunction.cardFactors r := by
      rw [ArithmeticFunction.cardFactors_pos_iff_one_lt]
      omega
    have homegaLe := fourFiveRough_cardFactors_le_four hr hB
    rw [Finset.mem_biUnion]
    exact ⟨ArithmeticFunction.cardFactors r,
      Finset.mem_Icc.mpr ⟨homegaPos, homegaLe⟩,
      mem_fourFiveRoughOmegaLayer.mpr ⟨hr, rfl⟩⟩
  · intro hr
    rw [Finset.mem_biUnion] at hr
    obtain ⟨j, _hj, hrj⟩ := hr
    exact (mem_fourFiveRoughOmegaLayer.mp hrj).1

/-- Cardinality form of the first-four-layer decomposition. -/
theorem fourFiveRoughInterval_card_eq_sum_omegaLayers
    {y A B : Nat} (hA : 1 ≤ A) (hB : B < (y + 1) ^ 5) :
    (fourFiveRoughInterval y A B).card =
      ∑ j ∈ Finset.Icc 1 4,
        (fourFiveRoughOmegaLayer j y A B).card := by
  rw [fourFiveRoughInterval_eq_biUnion_omegaLayers hA hB]
  exact Finset.card_biUnion
    (Set.pairwiseDisjoint_filter
      (fun r => ArithmeticFunction.cardFactors r)
      (Finset.Icc 1 4 : Set Nat) (fourFiveRoughInterval y A B))

/-- The repeated rough interval has the corresponding disjoint layer
decomposition. -/
theorem fourFiveRoughRepeatedInterval_card_eq_sum_omegaLayers
    {y A B : Nat} (hA : 1 ≤ A) (hB : B < (y + 1) ^ 5) :
    (fourFiveRoughRepeatedInterval y A B).card =
      ∑ j ∈ Finset.Icc 1 4,
        (fourFiveRoughRepeatedOmegaLayer j y A B).card := by
  have hsubset : fourFiveRoughRepeatedInterval y A B ⊆
      fourFiveRoughInterval y A B := Finset.filter_subset _ _
  have hall : ∀ r, r ∈ fourFiveRoughRepeatedInterval y A B ->
      ArithmeticFunction.cardFactors r ∈ Finset.Icc 1 4 := by
    intro r hr
    have hrRough := hsubset hr
    have hrData := mem_fourFiveRoughInterval.mp hrRough
    have homegaPos : 0 < ArithmeticFunction.cardFactors r := by
      rw [ArithmeticFunction.cardFactors_pos_iff_one_lt]
      omega
    exact Finset.mem_Icc.mpr
      ⟨homegaPos, fourFiveRough_cardFactors_le_four hrRough hB⟩
  change (fourFiveRoughRepeatedInterval y A B).card =
    ∑ j ∈ Finset.Icc 1 4,
      ((fourFiveRoughRepeatedInterval y A B).filter
        (fun r => ArithmeticFunction.cardFactors r = j)).card
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_eq_self.mpr hall]

/-! ## Ordered prime-factor lists -/







/-- Distinct permutations never outnumber all `Omega(r)!` generated
permutations. -/
theorem fourFiveOrderedPrimeMultiplicity_le_factorial (r : Nat) :
    fourFiveOrderedPrimeMultiplicity r ≤
      (ArithmeticFunction.cardFactors r).factorial := by
  unfold fourFiveOrderedPrimeMultiplicity
  calc
    r.primeFactorsList.permutations.toFinset.card ≤
        r.primeFactorsList.permutations.length :=
      List.toFinset_card_le
        (l := r.primeFactorsList.permutations)
    _ = r.primeFactorsList.length.factorial :=
      List.length_permutations r.primeFactorsList
    _ = (ArithmeticFunction.cardFactors r).factorial := by
      rw [ArithmeticFunction.cardFactors_apply]

/-- On a squarefree integer all permutations of the prime factors are
distinct, so the ordered multiplicity is exactly `Omega(r)!`. -/
theorem fourFiveOrderedPrimeMultiplicity_eq_factorial_of_squarefree
    {r : Nat} (hr : Squarefree r) :
    fourFiveOrderedPrimeMultiplicity r =
      (ArithmeticFunction.cardFactors r).factorial := by
  unfold fourFiveOrderedPrimeMultiplicity
  calc
    r.primeFactorsList.permutations.toFinset.card =
        r.primeFactorsList.permutations.length :=
      List.toFinset_card_of_nodup
        (List.nodup_permutations r.primeFactorsList
          hr.nodup_primeFactorsList)
    _ = r.primeFactorsList.length.factorial :=
      List.length_permutations r.primeFactorsList
    _ = (ArithmeticFunction.cardFactors r).factorial := by
      rw [ArithmeticFunction.cardFactors_apply]



/-- Intrinsic description of the ordered lists: length `j`, product in the
physical interval, and every entry a prime greater than `y`. -/
theorem mem_fourFiveOrderedPrimeFactorLists_iff
    {j y A B : Nat} {l : List Nat} :
    l ∈ fourFiveOrderedPrimeFactorLists j y A B ↔
      l.length = j ∧ A < l.prod ∧ l.prod ≤ B ∧
        ∀ q, q ∈ l -> q.Prime ∧ y < q := by
  constructor
  · intro hl
    obtain ⟨r, hr, hlr⟩ := mem_fourFiveOrderedPrimeFactorLists.mp hl
    have hrRough := (mem_fourFiveRoughOmegaLayer.mp hr).1
    have hrData := mem_fourFiveRoughInterval.mp hrRough
    have hrPos : 0 < r := by omega
    have hprod : l.prod = r :=
      hlr.prod_eq.trans (Nat.prod_primeFactorsList hrPos.ne')
    have hlength : l.length = j := by
      calc
        l.length = r.primeFactorsList.length := hlr.length_eq
        _ = ArithmeticFunction.cardFactors r := by
          rw [ArithmeticFunction.cardFactors_apply]
        _ = j := (mem_fourFiveRoughOmegaLayer.mp hr).2
    refine ⟨hlength, ?_, ?_, ?_⟩
    · simpa only [hprod] using hrData.1
    · simpa only [hprod] using hrData.2.1
    · intro q hql
      have hqr : q ∈ r.primeFactorsList := hlr.mem_iff.mp hql
      exact ⟨Nat.prime_of_mem_primeFactorsList hqr,
        hrData.2.2 q hqr⟩
  · rintro ⟨hlength, hA, hB, hprime⟩
    let r := l.prod
    have hlr : List.Perm l r.primeFactorsList := by
      apply Nat.primeFactorsList_unique
      · rfl
      · intro q hq
        exact (hprime q hq).1
    have hrRough : r ∈ fourFiveRoughInterval y A B := by
      apply mem_fourFiveRoughInterval.mpr
      refine ⟨hA, hB, ?_⟩
      intro q hqr
      have hql : q ∈ l := hlr.mem_iff.mpr hqr
      exact (hprime q hql).2
    have homega : ArithmeticFunction.cardFactors r = j := by
      calc
        ArithmeticFunction.cardFactors r = r.primeFactorsList.length :=
          ArithmeticFunction.cardFactors_apply
        _ = l.length := hlr.length_eq.symm
        _ = j := hlength
    exact mem_fourFiveOrderedPrimeFactorLists.mpr
      ⟨r, mem_fourFiveRoughOmegaLayer.mpr ⟨hrRough, homega⟩, hlr⟩

/-- Ordered-list fibres for two different products are disjoint. -/
theorem fourFiveOrderedPrimeFactorListFibers_pairwiseDisjoint
    (j y A B : Nat) :
    ((fourFiveRoughOmegaLayer j y A B : Finset Nat) : Set Nat).PairwiseDisjoint
      (fun r => r.primeFactorsList.permutations.toFinset) := by
  intro r hr s hs hrs
  change Disjoint (r.primeFactorsList.permutations.toFinset)
    (s.primeFactorsList.permutations.toFinset)
  rw [Finset.disjoint_left]
  intro l hlr hls
  have hrRough := (mem_fourFiveRoughOmegaLayer.mp hr).1
  have hsRough := (mem_fourFiveRoughOmegaLayer.mp hs).1
  have hrPos : 0 < r := by
    have := mem_fourFiveRoughInterval.mp hrRough
    omega
  have hsPos : 0 < s := by
    have := mem_fourFiveRoughInterval.mp hsRough
    omega
  have hlrPerm : List.Perm l r.primeFactorsList := by
    simpa only [List.mem_toFinset, List.mem_permutations] using hlr
  have hlsPerm : List.Perm l s.primeFactorsList := by
    simpa only [List.mem_toFinset, List.mem_permutations] using hls
  apply hrs
  calc
    r = r.primeFactorsList.prod :=
      (Nat.prod_primeFactorsList hrPos.ne').symm
    _ = l.prod := hlrPerm.prod_eq.symm
    _ = s.primeFactorsList.prod := hlsPerm.prod_eq
    _ = s := Nat.prod_primeFactorsList hsPos.ne'

/-- The cardinality of the literal ordered-list set is the layer mass. -/
theorem fourFiveOrderedPrimeFactorLists_card
    (j y A B : Nat) :
    (fourFiveOrderedPrimeFactorLists j y A B).card =
      fourFiveOrderedPrimeLayerMass j y A B := by
  unfold fourFiveOrderedPrimeFactorLists fourFiveOrderedPrimeLayerMass
  exact Finset.card_biUnion
    (fourFiveOrderedPrimeFactorListFibers_pairwiseDisjoint j y A B)

/-! ## Factorial weighting ∧ the repeated-prime deficit -/

/-- The ordered mass never exceeds `j!` times the ordinary layer count. -/
theorem fourFiveOrderedPrimeLayerMass_le_factorial_mul_card
    (j y A B : Nat) :
    fourFiveOrderedPrimeLayerMass j y A B ≤
      j.factorial * (fourFiveRoughOmegaLayer j y A B).card := by
  unfold fourFiveOrderedPrimeLayerMass
  calc
    (∑ r ∈ fourFiveRoughOmegaLayer j y A B,
        fourFiveOrderedPrimeMultiplicity r) ≤
        ∑ _r ∈ fourFiveRoughOmegaLayer j y A B, j.factorial := by
      apply Finset.sum_le_sum
      intro r hr
      have homega := (mem_fourFiveRoughOmegaLayer.mp hr).2
      simpa only [homega] using
        fourFiveOrderedPrimeMultiplicity_le_factorial r
    _ = j.factorial * (fourFiveRoughOmegaLayer j y A B).card := by
      simp [Nat.mul_comm]

/-- The possible factorial deficit is supported entirely on the repeated
prime layer. -/
theorem factorial_mul_card_le_orderedPrimeLayerMass_add_repeated
    (j y A B : Nat) :
    j.factorial * (fourFiveRoughOmegaLayer j y A B).card ≤
      fourFiveOrderedPrimeLayerMass j y A B +
        j.factorial *
          (fourFiveRoughRepeatedOmegaLayer j y A B).card := by
  let S := fourFiveRoughOmegaLayer j y A B
  let Q := S.filter (fun r => Squarefree r)
  have hmassSquare : j.factorial * Q.card ≤
      fourFiveOrderedPrimeLayerMass j y A B := by
    calc
      j.factorial * Q.card = ∑ _r ∈ Q, j.factorial := by
        simp [Nat.mul_comm]
      _ = ∑ r ∈ Q, fourFiveOrderedPrimeMultiplicity r := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrData := Finset.mem_filter.mp hr
        have homega := (mem_fourFiveRoughOmegaLayer.mp hrData.1).2
        symm
        simpa only [homega] using
          fourFiveOrderedPrimeMultiplicity_eq_factorial_of_squarefree
            hrData.2
      _ ≤ ∑ r ∈ S, fourFiveOrderedPrimeMultiplicity r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
        intro r _hrS _hrQ
        exact Nat.zero_le _
      _ = fourFiveOrderedPrimeLayerMass j y A B := by
        rfl
  have hpartition : Q.card +
      (fourFiveRoughRepeatedOmegaLayer j y A B).card = S.card := by
    rw [fourFiveRoughRepeatedOmegaLayer_eq_filter_not_squarefree]
    change (S.filter (fun r => Squarefree r)).card +
        (S.filter (fun r => ¬Squarefree r)).card = S.card
    exact Finset.card_filter_add_card_filter_not
      (s := S) (fun r : Nat => Squarefree r)
  calc
    j.factorial * (fourFiveRoughOmegaLayer j y A B).card =
        j.factorial * S.card := by rfl
    _ = j.factorial *
        (Q.card + (fourFiveRoughRepeatedOmegaLayer j y A B).card) := by
      rw [hpartition]
    _ = j.factorial * Q.card +
        j.factorial *
          (fourFiveRoughRepeatedOmegaLayer j y A B).card := by
      rw [Nat.mul_add]
    _ ≤ fourFiveOrderedPrimeLayerMass j y A B +
        j.factorial *
          (fourFiveRoughRepeatedOmegaLayer j y A B).card :=
      Nat.add_le_add_right hmassSquare _

/-- Real normalized form of the upper factorial bound. -/
theorem fourFiveOrderedPrimeLayerRatio_le_card
    (j y A B : Nat) :
    (fourFiveOrderedPrimeLayerMass j y A B : Real) /
        (j.factorial : Real) ≤
      ((fourFiveRoughOmegaLayer j y A B).card : Real) := by
  have hfac : (0 : Real) < (j.factorial : Real) := by positivity
  apply (div_le_iff₀ hfac).2
  have hnat :=
    fourFiveOrderedPrimeLayerMass_le_factorial_mul_card j y A B
  have hreal :
      (fourFiveOrderedPrimeLayerMass j y A B : Real) ≤
        (j.factorial : Real) *
          ((fourFiveRoughOmegaLayer j y A B).card : Real) := by
    exact_mod_cast hnat
  simpa only [mul_comm] using hreal

/-- Layerwise ordered-to-unordered comparison. -/
theorem abs_fourFiveRoughOmegaLayer_card_sub_orderedRatio_le_repeated
    (j y A B : Nat) :
    abs (((fourFiveRoughOmegaLayer j y A B).card : Real) -
        (fourFiveOrderedPrimeLayerMass j y A B : Real) /
          (j.factorial : Real)) ≤
      ((fourFiveRoughRepeatedOmegaLayer j y A B).card : Real) := by
  have hratio := fourFiveOrderedPrimeLayerRatio_le_card j y A B
  have hnonneg : 0 ≤
      ((fourFiveRoughOmegaLayer j y A B).card : Real) -
        (fourFiveOrderedPrimeLayerMass j y A B : Real) /
          (j.factorial : Real) := sub_nonneg.mpr hratio
  rw [abs_of_nonneg hnonneg]
  have hfac : (0 : Real) < (j.factorial : Real) := by positivity
  have hnat :=
    factorial_mul_card_le_orderedPrimeLayerMass_add_repeated j y A B
  have hreal :
      (j.factorial : Real) *
          ((fourFiveRoughOmegaLayer j y A B).card : Real) ≤
        (fourFiveOrderedPrimeLayerMass j y A B : Real) +
          (j.factorial : Real) *
            ((fourFiveRoughRepeatedOmegaLayer j y A B).card : Real) := by
    exact_mod_cast hnat
  have hcancel :
      ((fourFiveOrderedPrimeLayerMass j y A B : Real) /
          (j.factorial : Real)) * (j.factorial : Real) =
        (fourFiveOrderedPrimeLayerMass j y A B : Real) :=
    div_mul_cancel₀ _ hfac.ne'
  nlinarith



/-- The entire ordered-to-unordered discrepancy is bounded by the single
nonsquarefree rough count. -/
theorem abs_fourFiveRoughInterval_card_sub_orderedPrimeMixture_le_repeated
    {y A B : Nat} (hA : 1 ≤ A) (hB : B < (y + 1) ^ 5) :
    abs (((fourFiveRoughInterval y A B).card : Real) -
        fourFiveOrderedPrimeMixture y A B) ≤
      ((fourFiveRoughRepeatedInterval y A B).card : Real) := by
  have hcardNat := fourFiveRoughInterval_card_eq_sum_omegaLayers hA hB
  have hcardReal :
      ((fourFiveRoughInterval y A B).card : Real) =
        ∑ j ∈ Finset.Icc 1 4,
          ((fourFiveRoughOmegaLayer j y A B).card : Real) := by
    exact_mod_cast hcardNat
  have hrepeatedNat :=
    fourFiveRoughRepeatedInterval_card_eq_sum_omegaLayers hA hB
  have hrepeatedReal :
      ((fourFiveRoughRepeatedInterval y A B).card : Real) =
        ∑ j ∈ Finset.Icc 1 4,
          ((fourFiveRoughRepeatedOmegaLayer j y A B).card : Real) := by
    exact_mod_cast hrepeatedNat
  have htermNonneg : ∀ j, j ∈ Finset.Icc 1 4 -> 0 ≤
      ((fourFiveRoughOmegaLayer j y A B).card : Real) -
        (fourFiveOrderedPrimeLayerMass j y A B : Real) /
          (j.factorial : Real) := by
    intro j _hj
    exact sub_nonneg.mpr
      (fourFiveOrderedPrimeLayerRatio_le_card j y A B)
  rw [hcardReal]
  unfold fourFiveOrderedPrimeMixture
  rw [← Finset.sum_sub_distrib,
    abs_of_nonneg (Finset.sum_nonneg fun j hj => htermNonneg j hj)]
  calc
    (∑ j ∈ Finset.Icc 1 4,
        (((fourFiveRoughOmegaLayer j y A B).card : Real) -
          (fourFiveOrderedPrimeLayerMass j y A B : Real) /
            (j.factorial : Real))) ≤
        ∑ j ∈ Finset.Icc 1 4,
          ((fourFiveRoughRepeatedOmegaLayer j y A B).card : Real) := by
      apply Finset.sum_le_sum
      intro j hj
      have h :=
        abs_fourFiveRoughOmegaLayer_card_sub_orderedRatio_le_repeated
          j y A B
      simpa only [abs_of_nonneg (htermNonneg j hj)] using h
    _ = ((fourFiveRoughRepeatedInterval y A B).card : Real) :=
      hrepeatedReal.symm

/-! ## The repeated-prime square ledger -/









/-- Every nonsquarefree rough integer has a repeated prime factor above the
roughness threshold. -/
theorem fourFiveRoughRepeatedInterval_subset_repeatedPrimeSquareSet
    (y A B : Nat) :
    fourFiveRoughRepeatedInterval y A B ⊆
      fourFiveRepeatedPrimeSquareSet y A B := by
  intro r hr
  have hrData := mem_fourFiveRoughRepeatedInterval.mp hr
  have hrRough := mem_fourFiveRoughInterval.mp hrData.1
  have hrPos : 0 < r := by omega
  have hnSquare : ¬Squarefree r := hrData.2
  rw [Nat.squarefree_iff_prime_squarefree] at hnSquare
  push_neg at hnSquare
  obtain ⟨q, hqPrime, hqSq⟩ := hnSquare
  have hqr : q ∣ r := (Nat.dvd_mul_right q q).trans hqSq
  have hqMem : q ∈ r.primeFactorsList :=
    (Nat.mem_primeFactorsList_iff_dvd hrPos.ne' hqPrime).mpr hqr
  exact mem_fourFiveRepeatedPrimeSquareSet.mpr
    ⟨hrRough.1, hrRough.2.1,
      ⟨q, hqPrime, hrRough.2.2 q hqMem, hqSq⟩⟩

/-- The repeated-prime set is covered by square-multiple fibres indexed by
all integers in `(y,B]`; primality can be discarded for an upper bound. -/
theorem fourFiveRepeatedPrimeSquareSet_subset_biUnion_squareMultiples
    (y A B : Nat) :
    fourFiveRepeatedPrimeSquareSet y A B ⊆
      (Finset.Ioc y B).biUnion
        (fun q => fourFiveSquareMultiples q B) := by
  intro r hr
  obtain ⟨_hrA, hrB, q, _hqPrime, hyq, hqSq⟩ :=
    mem_fourFiveRepeatedPrimeSquareSet.mp hr
  have hrPos : 0 < r := by omega
  have hqr : q ∣ r := (Nat.dvd_mul_right q q).trans hqSq
  have hqB : q ≤ B := (Nat.le_of_dvd hrPos hqr).trans hrB
  rw [Finset.mem_biUnion]
  exact ⟨q, Finset.mem_Ioc.mpr ⟨hyq, hqB⟩,
    mem_fourFiveSquareMultiples.mpr ⟨hrPos, hrB, hqSq⟩⟩

/-- Exact count of positive multiples of `q^2` through `B`. -/
theorem fourFiveSquareMultiples_card (q B : Nat) :
    (fourFiveSquareMultiples q B).card = B / (q * q) := by
  exact Nat.Ioc_filter_dvd_card_eq_div B (q * q)

/-- Reciprocal-square multiple counting gives the sharp elementary bound
`B/y` for the repeated-prime exceptional set. -/
theorem fourFiveRepeatedPrimeSquareSet_card_le_div
    {y A B : Nat} (hy : 0 < y) (hyB : y ≤ B) :
    ((fourFiveRepeatedPrimeSquareSet y A B).card : Real) ≤
      (B : Real) / (y : Real) := by
  have hcardNat : (fourFiveRepeatedPrimeSquareSet y A B).card ≤
      ∑ q ∈ Finset.Ioc y B, B / (q * q) := by
    calc
      (fourFiveRepeatedPrimeSquareSet y A B).card ≤
          ((Finset.Ioc y B).biUnion
            (fun q => fourFiveSquareMultiples q B)).card :=
        Finset.card_le_card
          (fourFiveRepeatedPrimeSquareSet_subset_biUnion_squareMultiples
            y A B)
      _ ≤ ∑ q ∈ Finset.Ioc y B,
          (fourFiveSquareMultiples q B).card := Finset.card_biUnion_le
      _ = ∑ q ∈ Finset.Ioc y B, B / (q * q) := by
        apply Finset.sum_congr rfl
        intro q _hq
        exact fourFiveSquareMultiples_card q B
  have hcardReal :
      ((fourFiveRepeatedPrimeSquareSet y A B).card : Real) ≤
        ∑ q ∈ Finset.Ioc y B, ((B / (q * q) : Nat) : Real) := by
    exact_mod_cast hcardNat
  calc
    ((fourFiveRepeatedPrimeSquareSet y A B).card : Real) ≤
        ∑ q ∈ Finset.Ioc y B, ((B / (q * q) : Nat) : Real) :=
      hcardReal
    _ ≤ ∑ q ∈ Finset.Ioc y B,
        (B : Real) / ((q * q : Nat) : Real) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact Nat.cast_div_le
    _ = ∑ q ∈ Finset.Ioc y B,
        (B : Real) * (((q : Real) ^ 2)⁻¹) := by
      apply Finset.sum_congr rfl
      intro q _hq
      norm_num only [Nat.cast_mul, div_eq_mul_inv, pow_two]
    _ = (B : Real) *
        (∑ q ∈ Finset.Ioc y B, (((q : Real) ^ 2)⁻¹)) := by
      rw [Finset.mul_sum]
    _ ≤ (B : Real) * ((y : Real)⁻¹ - (B : Real)⁻¹) := by
      exact mul_le_mul_of_nonneg_left
        (sum_Ioc_inv_sq_le_sub (α := ℝ) hy.ne' hyB)
        (Nat.cast_nonneg B)
    _ ≤ (B : Real) * (y : Real)⁻¹ := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg B)))
        (Nat.cast_nonneg B)
    _ = (B : Real) / (y : Real) := by
      rw [div_eq_mul_inv]

/-- The actual nonsquarefree rough interval inherits the same `B/y` bound. -/
theorem fourFiveRoughRepeatedInterval_card_le_div
    {y A B : Nat} (hy : 0 < y) (hyB : y ≤ B) :
    ((fourFiveRoughRepeatedInterval y A B).card : Real) ≤
      (B : Real) / (y : Real) := by
  calc
    ((fourFiveRoughRepeatedInterval y A B).card : Real) ≤
        ((fourFiveRepeatedPrimeSquareSet y A B).card : Real) := by
      exact_mod_cast Finset.card_le_card
        (fourFiveRoughRepeatedInterval_subset_repeatedPrimeSquareSet y A B)
    _ ≤ (B : Real) / (y : Real) :=
      fourFiveRepeatedPrimeSquareSet_card_le_div hy hyB

/-! ## Minimal analytic interface and transfer -/



/-- Transfer an ordered-prime mixture estimate to the ordinary rough count.
The only loss is the explicit repeated-prime cardinality. -/
theorem abs_fourFiveRoughInterval_card_sub_mainTerm_le_of_orderedEstimate
    {y A B : Nat} {mainTerm error : Real}
    (hA : 1 ≤ A) (hB : B < (y + 1) ^ 5)
    (hordered : FourFiveOrderedPrimeMixtureEstimate
      y A B mainTerm error) :
    abs (((fourFiveRoughInterval y A B).card : Real) - mainTerm) ≤
      ((fourFiveRoughRepeatedInterval y A B).card : Real) + error := by
  have hfinite :=
    abs_fourFiveRoughInterval_card_sub_orderedPrimeMixture_le_repeated hA hB
  have hsplit :
      ((fourFiveRoughInterval y A B).card : Real) - mainTerm =
        (((fourFiveRoughInterval y A B).card : Real) -
          fourFiveOrderedPrimeMixture y A B) +
        (fourFiveOrderedPrimeMixture y A B - mainTerm) := by
    ring
  rw [hsplit]
  calc
    abs ((((fourFiveRoughInterval y A B).card : Real) -
          fourFiveOrderedPrimeMixture y A B) +
        (fourFiveOrderedPrimeMixture y A B - mainTerm)) ≤
        abs (((fourFiveRoughInterval y A B).card : Real) -
          fourFiveOrderedPrimeMixture y A B) +
        abs (fourFiveOrderedPrimeMixture y A B - mainTerm) :=
      abs_add_le _ _
    _ ≤ ((fourFiveRoughRepeatedInterval y A B).card : Real) +
        error := add_le_add hfinite hordered

/-- Fully explicit finite reduction: after the ordered-prime estimate, the
remaining combinatorial error is at most `B/y`. -/
theorem abs_fourFiveRoughInterval_card_sub_mainTerm_le_div_add_error
    {y A B : Nat} {mainTerm error : Real}
    (hA : 1 ≤ A) (hB : B < (y + 1) ^ 5)
    (hy : 0 < y) (hyB : y ≤ B)
    (hordered : FourFiveOrderedPrimeMixtureEstimate
      y A B mainTerm error) :
    abs (((fourFiveRoughInterval y A B).card : Real) - mainTerm) ≤
      (B : Real) / (y : Real) + error := by
  exact (abs_fourFiveRoughInterval_card_sub_mainTerm_le_of_orderedEstimate
    hA hB hordered).trans
      (add_le_add
        (fourFiveRoughRepeatedInterval_card_le_div hy hyB) le_rfl)



end

end BankPaperRealization

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalPhysicalReindex -/
section


/-!
# Exact physical reindexing of the signed exceptional smooth core

This file is the finite, endpoint-exact bridge between the core-first
exceptional ledger and the four-to-five rough chamber.

The paper's exceptional condition is the literal real inequality

`2 * n / R < n ^ deltaStar`.

Accordingly, the natural lower endpoint for a rough label is the floor of
`2 * n / n ^ deltaStar`, not the quotient formed from the safe natural
ceiling used elsewhere for clean-list estimates.  After fixing a positive
smooth core `b`, multiplication by `b` gives a bijection between each
exceptional physical fibre and a rough interval whose lower endpoint is
clipped by that real exceptional floor.

The last theorem specializes the identity to the actual paper depth
`K0 + 1`, balanced alpha, upper-tail length, and logarithmic scale.  No
rough-counting estimate or asymptotic input occurs here.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## The literal real exceptional floor -/





/-! ## Three clipped rough physical intervals -/











/-! ## A generic physical smooth fibre -/





/-- The complementary factor of an intrinsic rough label times a positive
smooth integer is exactly that smooth integer. -/
theorem completeSmoothPart_mul_eq_of_isCompleteRoughLabel_of_smooth
    {y r b : Nat}
    (hr : IsCompleteRoughLabel y r)
    (hb : b ∈ Nat.smoothNumbers (y + 1)) :
    completeSmoothPart y (r * b) = b := by
  have hrough :=
    completeRoughLabel_mul_eq_of_isCompleteRoughLabel_of_smooth hr hb
  have hdecomp := completeRoughLabel_mul_completeSmoothPart y (r * b)
  rw [hrough] at hdecomp
  exact Nat.mul_left_cancel hr.1 hdecomp

/-- Fixing a positive smooth core makes multiplication by that core a
bijection from the exceptional physical fibre to its clipped rough
interval. -/
theorem roughCanonicalExceptionalPhysicalSmoothFiber_card_eq_clippedRoughInterval
    {n b lo hi : Nat} {deltaStar : Real}
    (hn : 0 < n) (hb : 0 < b)
    (hbSmooth : b ∈ Nat.smoothNumbers (yNat n + 1)) :
    (roughCanonicalExceptionalPhysicalSmoothFiber
        n lo hi deltaStar b).card =
      (roughCanonicalExceptionalClippedRoughInterval
        n deltaStar b lo hi).card := by
  apply Finset.card_bij
    (fun a _ha => completeRoughLabel (yNat n) a)
  · intro a ha
    have haData :=
      mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp ha
    have haPos : 0 < a := by omega
    let r := completeRoughLabel (yNat n) a
    have hr : IsCompleteRoughLabel (yNat n) r := by
      refine ⟨completeRoughLabel_pos (yNat n) a, ?_⟩
      intro p hp
      exact completeRoughLabel_factorization_support hp
    have hproduct :
        b * completeRoughLabel (yNat n) a = a := by
      simpa only [haData.2.2.2, Nat.mul_comm] using
        completeRoughLabel_mul_completeSmoothPart (yNat n) a
    apply
      (mem_roughCanonicalExceptionalClippedRoughInterval hn hb).mpr
    exact ⟨hr, haData.2.2.1,
      by simpa only [hproduct] using haData.1,
      by simpa only [hproduct] using haData.2.1⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have ha₁Data :=
      mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp ha₁
    have ha₂Data :=
      mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp ha₂
    calc
      a₁ = completeRoughLabel (yNat n) a₁ *
          completeSmoothPart (yNat n) a₁ :=
        (completeRoughLabel_mul_completeSmoothPart (yNat n) a₁).symm
      _ = completeRoughLabel (yNat n) a₂ *
          completeSmoothPart (yNat n) a₂ := by
        rw [heq, ha₁Data.2.2.2, ha₂Data.2.2.2]
      _ = a₂ :=
        completeRoughLabel_mul_completeSmoothPart (yNat n) a₂
  · intro r hrMem
    have hrData :=
      (mem_roughCanonicalExceptionalClippedRoughInterval hn hb).mp hrMem
    have hrough :=
      completeRoughLabel_mul_eq_of_isCompleteRoughLabel_of_smooth
        hrData.1 hbSmooth
    have hsmooth :=
      completeSmoothPart_mul_eq_of_isCompleteRoughLabel_of_smooth
        hrData.1 hbSmooth
    refine ⟨r * b, ?_, ?_⟩
    · apply
        mem_roughCanonicalExceptionalPhysicalSmoothFiber.mpr
      refine ⟨?_, ?_, ?_, hsmooth⟩
      · simpa only [Nat.mul_comm] using hrData.2.2.1
      · simpa only [Nat.mul_comm] using hrData.2.2.2
      · simpa only [hrough] using hrData.2.1
    · exact hrough

/-! ## Identification of the literal upper and lower fibres -/

/-- The already-defined literal upper exceptional fibre is the generic
physical smooth fibre on `(2n,2n+h]`. -/
theorem paperExceptionalSmoothFiber_eq_physicalSmoothFiber
    (n h b : Nat) (deltaStar : Real) :
    paperExceptionalSmoothFiber n h deltaStar b =
      roughCanonicalExceptionalPhysicalSmoothFiber
        n (2 * n) (2 * n + h) deltaStar b := by
  ext a
  simp only [mem_paperExceptionalSmoothFiber,
    mem_paperExceptionalUpperFactors, roughUpperBlock,
    Finset.mem_Ioc,
    mem_roughCanonicalExceptionalPhysicalSmoothFiber,
    RoughCanonicalExceptionalLabel]
  tauto

/-- Exact upper-fibre cardinality in the clipped rough interval. -/
theorem paperExceptionalSmoothFiber_card_eq_upperPhysicalRoughInterval
    {n h b : Nat} {deltaStar : Real}
    (hn : 0 < n) (hb : 0 < b)
    (hbSmooth : b ∈ Nat.smoothNumbers (yNat n + 1)) :
    (paperExceptionalSmoothFiber n h deltaStar b).card =
      (roughCanonicalExceptionalUpperPhysicalRoughInterval
        n h deltaStar b).card := by
  rw [paperExceptionalSmoothFiber_eq_physicalSmoothFiber]
  exact
    roughCanonicalExceptionalPhysicalSmoothFiber_card_eq_clippedRoughInterval
      hn hb hbSmooth

/-- The exceptional lower smooth fibre is the disjoint union of its high
and broad physical pieces. -/
theorem roughCanonicalExceptionalRawLowerSmoothFiber_eq_physical_union
    (n h K b : Nat) (deltaStar : Real) :
    roughCanonicalExceptionalRawLowerSmoothFiber
        n h K deltaStar b =
      roughCanonicalExceptionalPhysicalSmoothFiber
          n (2 * n - K * h) (2 * n) deltaStar b ∪
        roughCanonicalExceptionalPhysicalSmoothFiber
          n n (2 * n - K * h) deltaStar b := by
  ext a
  simp only [mem_roughCanonicalExceptionalRawLowerSmoothFiber,
    mem_roughCanonicalExceptionalRawLowerSet,
    roughRawCandidateSet, roughHighLowerBlock,
    roughBroadLowerBlock, Finset.mem_union, Finset.mem_Ioc,
    mem_roughCanonicalExceptionalPhysicalSmoothFiber,
    RoughCanonicalExceptionalLabel]
  tauto

/-- The high and broad exceptional physical fibres remain disjoint after
all exceptional and smooth-core filters. -/
theorem roughCanonicalExceptionalPhysicalSmoothFiber_high_disjoint_broad
    (n h K b : Nat) (deltaStar : Real) :
    Disjoint
      (roughCanonicalExceptionalPhysicalSmoothFiber
        n (2 * n - K * h) (2 * n) deltaStar b)
      (roughCanonicalExceptionalPhysicalSmoothFiber
        n n (2 * n - K * h) deltaStar b) := by
  rw [Finset.disjoint_left]
  intro a haHigh haBroad
  have haHighData :=
    mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp haHigh
  have haBroadData :=
    mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp haBroad
  omega

/-- Multiplication by the complete rough label does not affect fixed-head
coprimality.  Thus head freedom of a positive factor is exactly head
freedom of its complete smooth core. -/
theorem coprime_roughHeadModulus_iff_completeSmoothPart
    {W y a : Nat} (hWy : W ≤ y) (_ha : 0 < a) :
    Nat.Coprime a (roughHeadModulus W) ↔
      Nat.Coprime (completeSmoothPart y a) (roughHeadModulus W) := by
  let r := completeRoughLabel y a
  let b := completeSmoothPart y a
  have hr : IsCompleteRoughLabel y r := by
    refine ⟨completeRoughLabel_pos y a, ?_⟩
    intro p hp
    exact completeRoughLabel_factorization_support hp
  have hrCop :
      Nat.Coprime r (roughHeadModulus W) :=
    isCompleteRoughLabel_coprime_roughHeadModulus hWy hr
  have hproduct : r * b = a :=
    completeRoughLabel_mul_completeSmoothPart y a
  constructor
  · intro haCop
    rw [← hproduct] at haCop
    exact (Nat.coprime_mul_iff_left.mp haCop).2
  · intro hbCop
    rw [← hproduct]
    exact Nat.coprime_mul_iff_left.mpr ⟨hrCop, hbCop⟩

/-- On the exceptional high fibre the raw weight is the one constant
selected by head freedom of the fixed smooth core. -/
theorem roughHeadCompatibleRawWeight_eq_highCoreCoefficient
    {W n h K a b : Nat} {deltaStar alpha beta logScale : Real}
    (hWy : W ≤ yNat n)
    (ha : a ∈ roughCanonicalExceptionalPhysicalSmoothFiber
      n (2 * n - K * h) (2 * n) deltaStar b) :
    roughHeadCompatibleRawWeight
        W n h K alpha beta logScale a =
      if Nat.Coprime b (roughHeadModulus W) then alpha else 0 := by
  have haData :=
    mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp ha
  have haPos : 0 < a := by omega
  have hcop :=
    coprime_roughHeadModulus_iff_completeSmoothPart hWy haPos
  rw [haData.2.2.2] at hcop
  have haHigh : a ∈ roughHighLowerBlock n h K := by
    simpa only [roughHighLowerBlock, Finset.mem_Ioc] using
      And.intro haData.1 haData.2.1
  have haBroad : a ∉ roughBroadLowerBlock n h K := by
    intro haBroad
    exact
      (Finset.disjoint_left.mp
        (roughHighLowerBlock_disjoint_roughBroadLowerBlock n h K))
        haHigh haBroad
  by_cases hbCop : Nat.Coprime b (roughHeadModulus W)
  · have haCop : Nat.Coprime a (roughHeadModulus W) :=
      hcop.mpr hbCop
    rw [roughHeadCompatibleRawWeight, if_pos haCop, if_pos hbCop]
    simp only [roughFiniteIndicator, if_pos haHigh, if_neg haBroad,
      mul_one, mul_zero, add_zero]
  · have haCop : ¬Nat.Coprime a (roughHeadModulus W) := by
      exact fun h => hbCop (hcop.mp h)
    rw [roughHeadCompatibleRawWeight, if_neg haCop, if_neg hbCop]

/-- On the exceptional broad fibre the raw weight is the broad constant
selected by head freedom of the fixed smooth core. -/
theorem roughHeadCompatibleRawWeight_eq_broadCoreCoefficient
    {W n h K a b : Nat} {deltaStar alpha beta logScale : Real}
    (hWy : W ≤ yNat n)
    (ha : a ∈ roughCanonicalExceptionalPhysicalSmoothFiber
      n n (2 * n - K * h) deltaStar b) :
    roughHeadCompatibleRawWeight
        W n h K alpha beta logScale a =
      if Nat.Coprime b (roughHeadModulus W) then
        beta / logScale else 0 := by
  have haData :=
    mem_roughCanonicalExceptionalPhysicalSmoothFiber.mp ha
  have haPos : 0 < a := by omega
  have hcop :=
    coprime_roughHeadModulus_iff_completeSmoothPart hWy haPos
  rw [haData.2.2.2] at hcop
  have haBroad : a ∈ roughBroadLowerBlock n h K := by
    simpa only [roughBroadLowerBlock, Finset.mem_Ioc] using
      And.intro haData.1 haData.2.1
  have haHigh : a ∉ roughHighLowerBlock n h K := by
    intro haHigh
    exact
      (Finset.disjoint_left.mp
        (roughHighLowerBlock_disjoint_roughBroadLowerBlock n h K))
        haHigh haBroad
  by_cases hbCop : Nat.Coprime b (roughHeadModulus W)
  · have haCop : Nat.Coprime a (roughHeadModulus W) :=
      hcop.mpr hbCop
    rw [roughHeadCompatibleRawWeight, if_pos haCop, if_pos hbCop]
    simp only [roughFiniteIndicator, if_neg haHigh, if_pos haBroad,
      mul_zero, mul_one, zero_add]
  · have haCop : ¬Nat.Coprime a (roughHeadModulus W) := by
      exact fun h => hbCop (hcop.mp h)
    rw [roughHeadCompatibleRawWeight, if_neg haCop, if_neg hbCop]

/-- Exact weighted lower-fibre reindexing into the two clipped rough
physical intervals. -/
theorem sum_roughCanonicalExceptionalRawLowerSmoothFiber_rawWeight_eq_twoPhysicalIntervals
    {W n h K b : Nat} {deltaStar alpha beta logScale : Real}
    (hn : 0 < n) (hb : 0 < b) (hWy : W ≤ yNat n)
    (hbSmooth : b ∈ Nat.smoothNumbers (yNat n + 1)) :
    (∑ a ∈ roughCanonicalExceptionalRawLowerSmoothFiber
        n h K deltaStar b,
      roughHeadCompatibleRawWeight
        W n h K alpha beta logScale a) =
      (if Nat.Coprime b (roughHeadModulus W) then alpha else 0) *
          ((roughCanonicalExceptionalHighPhysicalRoughInterval
            n h K deltaStar b).card : Real) +
        (if Nat.Coprime b (roughHeadModulus W) then
            beta / logScale else 0) *
          ((roughCanonicalExceptionalBroadPhysicalRoughInterval
            n h K deltaStar b).card : Real) := by
  let highFiber :=
    roughCanonicalExceptionalPhysicalSmoothFiber
      n (2 * n - K * h) (2 * n) deltaStar b
  let broadFiber :=
    roughCanonicalExceptionalPhysicalSmoothFiber
      n n (2 * n - K * h) deltaStar b
  let highCoefficient : Real :=
    if Nat.Coprime b (roughHeadModulus W) then alpha else 0
  let broadCoefficient : Real :=
    if Nat.Coprime b (roughHeadModulus W) then
      beta / logScale else 0
  have hhigh :
      (∑ a ∈ highFiber,
        roughHeadCompatibleRawWeight
          W n h K alpha beta logScale a) =
        highCoefficient * (highFiber.card : Real) := by
    calc
      (∑ a ∈ highFiber,
          roughHeadCompatibleRawWeight
            W n h K alpha beta logScale a) =
          ∑ _a ∈ highFiber, highCoefficient := by
        apply Finset.sum_congr rfl
        intro a ha
        exact
          roughHeadCompatibleRawWeight_eq_highCoreCoefficient
            hWy ha
      _ = highCoefficient * (highFiber.card : Real) := by
        simp [mul_comm]
  have hbroad :
      (∑ a ∈ broadFiber,
        roughHeadCompatibleRawWeight
          W n h K alpha beta logScale a) =
        broadCoefficient * (broadFiber.card : Real) := by
    calc
      (∑ a ∈ broadFiber,
          roughHeadCompatibleRawWeight
            W n h K alpha beta logScale a) =
          ∑ _a ∈ broadFiber, broadCoefficient := by
        apply Finset.sum_congr rfl
        intro a ha
        exact
          roughHeadCompatibleRawWeight_eq_broadCoreCoefficient
            hWy ha
      _ = broadCoefficient * (broadFiber.card : Real) := by
        simp [mul_comm]
  have hhighCard :
      highFiber.card =
        (roughCanonicalExceptionalHighPhysicalRoughInterval
          n h K deltaStar b).card := by
    exact
      roughCanonicalExceptionalPhysicalSmoothFiber_card_eq_clippedRoughInterval
        hn hb hbSmooth
  have hbroadCard :
      broadFiber.card =
        (roughCanonicalExceptionalBroadPhysicalRoughInterval
          n h K deltaStar b).card := by
    exact
      roughCanonicalExceptionalPhysicalSmoothFiber_card_eq_clippedRoughInterval
        hn hb hbSmooth
  rw [roughCanonicalExceptionalRawLowerSmoothFiber_eq_physical_union,
    Finset.sum_union
      (roughCanonicalExceptionalPhysicalSmoothFiber_high_disjoint_broad
        n h K b deltaStar)]
  change
    (∑ a ∈ highFiber,
        roughHeadCompatibleRawWeight
          W n h K alpha beta logScale a) +
      (∑ a ∈ broadFiber,
        roughHeadCompatibleRawWeight
          W n h K alpha beta logScale a) = _
  rw [hhigh, hbroad, hhighCard, hbroadCard]

/-! ## The exact three-piece core identity -/

/-- For a positive smooth core, the literal signed exceptional core mass is
exactly the upper clipped rough count minus the two raw-weighted clipped
lower rough counts. -/
theorem roughCanonicalSignedExceptionalCoreMass_eq_threePhysicalIntervals
    {W n h K b : Nat} {deltaStar alpha beta logScale : Real}
    (hn : 0 < n) (hb : 0 < b) (hWy : W ≤ yNat n)
    (hbSmooth : b ∈ Nat.smoothNumbers (yNat n + 1)) :
    roughCanonicalSignedExceptionalCoreMass
        n h K deltaStar
        (roughHeadCompatibleRawWeight
          W n h K alpha beta logScale) b =
      ((roughCanonicalExceptionalUpperPhysicalRoughInterval
        n h deltaStar b).card : Real) -
        ((if Nat.Coprime b (roughHeadModulus W) then alpha else 0) *
            ((roughCanonicalExceptionalHighPhysicalRoughInterval
              n h K deltaStar b).card : Real) +
          (if Nat.Coprime b (roughHeadModulus W) then
              beta / logScale else 0) *
            ((roughCanonicalExceptionalBroadPhysicalRoughInterval
              n h K deltaStar b).card : Real)) := by
  unfold roughCanonicalSignedExceptionalCoreMass
  rw [paperExceptionalSmoothFiber_card_eq_upperPhysicalRoughInterval
      hn hb hbSmooth,
    sum_roughCanonicalExceptionalRawLowerSmoothFiber_rawWeight_eq_twoPhysicalIntervals
      hn hb hWy hbSmooth]

/-- Every positive core in the canonical common prefix is automatically
`yNat n`-smooth once the whole prefix lies below `yNat n`. -/
theorem smooth_of_mem_exceptionalCorePrefix
    {n b : Nat} {deltaStar : Real}
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hcutY : 2 * tangentPaperExceptionalCutoff deltaStar n ≤ yNat n) :
    b ∈ Nat.smoothNumbers (yNat n + 1) := by
  have hbData := Finset.mem_Icc.mp hb
  apply Nat.mem_smoothNumbers_of_lt hbData.1
  exact Nat.lt_succ_of_le (hbData.2.trans hcutY)

/-- Core-prefix form of the exact three-piece identity.  This is the form
needed by both the deep prefix and the one cutoff band. -/
theorem roughCanonicalSignedExceptionalCoreMass_eq_threePhysicalIntervals_of_mem_prefix
    {W n h K b : Nat} {deltaStar alpha beta logScale : Real}
    (hn : 0 < n) (hWy : W ≤ yNat n)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hcutY : 2 * tangentPaperExceptionalCutoff deltaStar n ≤ yNat n) :
    roughCanonicalSignedExceptionalCoreMass
        n h K deltaStar
        (roughHeadCompatibleRawWeight
          W n h K alpha beta logScale) b =
      ((roughCanonicalExceptionalUpperPhysicalRoughInterval
        n h deltaStar b).card : Real) -
        ((if Nat.Coprime b (roughHeadModulus W) then alpha else 0) *
            ((roughCanonicalExceptionalHighPhysicalRoughInterval
              n h K deltaStar b).card : Real) +
          (if Nat.Coprime b (roughHeadModulus W) then
              beta / logScale else 0) *
            ((roughCanonicalExceptionalBroadPhysicalRoughInterval
              n h K deltaStar b).card : Real)) := by
  exact roughCanonicalSignedExceptionalCoreMass_eq_threePhysicalIntervals
    hn (Finset.mem_Icc.mp hb).1 hWy
      (smooth_of_mem_exceptionalCorePrefix hb hcutY)

/-- Paper-parameter specialization: actual upper-tail length, actual
balanced alpha, logarithmic scale `L n`, and the required positive chamber
depth `K0 + 1`.  This is still a finite equality; positivity and size
conditions for later kernel freezing are intentionally not hidden here. -/
theorem roughCanonicalSignedExceptionalCoreMass_paper_K0_succ_eq_threePhysicalIntervals
    {W n K0 b : Nat} {c deltaStar beta : Real}
    (hn : 0 < n) (hWy : W ≤ yNat n)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hcutY : 2 * tangentPaperExceptionalCutoff deltaStar n ≤ yNat n) :
    roughCanonicalSignedExceptionalCoreMass
        n (upperTailLength c n) (K0 + 1) deltaStar
        (roughHeadCompatibleRawWeight
          W n (upperTailLength c n) (K0 + 1)
          (roughHeadBalancedAlpha
            W n (upperTailLength c n) (K0 + 1) beta (L n))
          beta (L n)) b =
      ((roughCanonicalExceptionalUpperPhysicalRoughInterval
        n (upperTailLength c n) deltaStar b).card : Real) -
        ((if Nat.Coprime b (roughHeadModulus W) then
            roughHeadBalancedAlpha
              W n (upperTailLength c n) (K0 + 1) beta (L n)
          else 0) *
            ((roughCanonicalExceptionalHighPhysicalRoughInterval
              n (upperTailLength c n) (K0 + 1) deltaStar b).card : Real) +
          (if Nat.Coprime b (roughHeadModulus W) then
              beta / L n else 0) *
            ((roughCanonicalExceptionalBroadPhysicalRoughInterval
              n (upperTailLength c n) (K0 + 1) deltaStar b).card :
                Real)) := by
  exact
    roughCanonicalSignedExceptionalCoreMass_eq_threePhysicalIntervals_of_mem_prefix
      hn hWy hb hcutY

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperFourFivePrimeEndpoint -/
section


/-!
# The prime-counting endpoint used by the four/five chamber

The ordered-prime calculation needs a local prime-counting estimate with
enough logarithmic saving to survive the later partial summations.  This
file derives that estimate from the already audited power-saving PNT for
Chebyshev's theta function.

The main term below is the standard two-endpoint logarithmic-integral
increment

`B / log B - A / log A + integral_A^B dt / log(t)^2`.

Keeping this exact integration-by-parts presentation avoids introducing a
new global normalization for `li`.  Subtracting Mathlib's exact
`primeCounting_eq_theta_div_log_add_integral` identity at `A` and `B`
then leaves only the theta error.  A fourth-log theta error gives a
fifth-log local prime-counting error, uniformly in both endpoints.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory
open Erdos390.Full.PrimeBandQuadrature





private lemma intervalIntegrable_fourFivePrimeCountingThetaKernel
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    IntervalIntegrable
      (fun t : Real => Chebyshev.theta t / (t * Real.log t ^ 2))
      volume A B := by
  have hfull := Chebyshev.integrableOn_theta_div_id_mul_log_sq B
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
  apply hfull.mono_set
  intro t ht
  exact Set.mem_Icc.mpr (by
    constructor
    · exact hA.trans ht.1
    · exact ht.2)

private lemma continuousOn_fourFivePrimeCountingMainKernel
    {A B : Real} (hA : 2 <= A) :
    ContinuousOn (fun t : Real => 1 / Real.log t ^ 2) (Icc A B) := by
  intro t ht
  have ht1 : 1 < t := by linarith [hA, ht.1]
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
  have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  exact ContinuousAt.continuousWithinAt
    ((continuousAt_const.div
      ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlog0)))

private lemma intervalIntegrable_fourFivePrimeCountingMainKernel
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    IntervalIntegrable (fun t : Real => 1 / Real.log t ^ 2)
      volume A B :=
  (continuousOn_fourFivePrimeCountingMainKernel (A := A) (B := B) hA)
    |>.intervalIntegrable_of_Icc hAB

private lemma hasDerivAt_fourFive_id_div_log
    {x : Real} (hx : 1 < x) :
    HasDerivAt (fun t : Real => t / Real.log t)
      ((Real.log x - 1) / Real.log x ^ 2) x := by
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have hlog0 : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  convert (hasDerivAt_id x).div (Real.hasDerivAt_log hx0) hlog0 using 1;
    simp only [id_eq];
    field_simp [hx0, hlog0]

private lemma intervalIntegrable_fourFivePrimeCountingInvLogKernel
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    IntervalIntegrable (fun t : Real => 1 / Real.log t) volume A B := by
  apply ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hAB
  intro t ht
  have ht1 : 1 < t := by linarith [hA, ht.1]
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
  have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  exact ContinuousAt.continuousWithinAt
    (continuousAt_const.div (Real.continuousAt_log ht0) hlog0)

/-- The displayed main term really is the logarithmic-integral increment
`integral_A^B dt / log t`; the definition merely stores its partial-
integration normal form used by the theta identity. -/
theorem fourFiveLogIntegralIncrement_eq_integral_inv_log
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    fourFiveLogIntegralIncrement A B =
      ∫ t in A..B, 1 / Real.log t := by
  have hderiv :
      (∫ t in A..B, (Real.log t - 1) / Real.log t ^ 2) =
        B / Real.log B - A / Real.log A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hAB] at ht
      exact hasDerivAt_fourFive_id_div_log (by linarith [hA, ht.1])
    · have hmain :=
        intervalIntegrable_fourFivePrimeCountingMainKernel hA hAB
      have hinv :=
        intervalIntegrable_fourFivePrimeCountingInvLogKernel hA hAB
      have hsub := hinv.sub hmain
      apply hsub.congr
      intro t ht
      have ht1 : 1 < t := by
        rw [uIoc_of_le hAB] at ht
        linarith [hA, ht.1]
      have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
      field_simp [hlog0]
  have hinv :=
    intervalIntegrable_fourFivePrimeCountingInvLogKernel hA hAB
  have hmain :=
    intervalIntegrable_fourFivePrimeCountingMainKernel hA hAB
  have hsplit :
      (∫ t in A..B, (Real.log t - 1) / Real.log t ^ 2) =
        (∫ t in A..B, 1 / Real.log t) -
          ∫ t in A..B, 1 / Real.log t ^ 2 := by
    rw [← intervalIntegral.integral_sub hinv hmain]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : 1 < t := by
      rw [uIcc_of_le hAB] at ht
      linarith [hA, ht.1]
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    field_simp [hlog0]
  unfold fourFiveLogIntegralIncrement
  rw [← hderiv, hsplit]
  ring

private lemma fourFivePrimeCountingThetaKernel_eq_main_add_error
    {t : Real} (ht : 1 < t) :
    Chebyshev.theta t / (t * Real.log t ^ 2) =
      1 / Real.log t ^ 2 + fourFivePrimeCountingErrorKernel t := by
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht)
  have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  unfold fourFivePrimeCountingErrorKernel thetaError
  field_simp [ht0, hlog0]; ring

private lemma intervalIntegrable_fourFivePrimeCountingErrorKernel
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    IntervalIntegrable fourFivePrimeCountingErrorKernel volume A B := by
  have htheta :=
    intervalIntegrable_fourFivePrimeCountingThetaKernel hA hAB
  have hmain :=
    intervalIntegrable_fourFivePrimeCountingMainKernel hA hAB
  have hsub := htheta.sub hmain
  apply hsub.congr
  intro t ht
  change Chebyshev.theta t / (t * Real.log t ^ 2) -
      1 / Real.log t ^ 2 = fourFivePrimeCountingErrorKernel t
  rw [fourFivePrimeCountingThetaKernel_eq_main_add_error (by
    rw [uIoc_of_le hAB] at ht
    linarith [hA, ht.1])]
  ring

private lemma integral_fourFivePrimeCountingThetaKernel_sub
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    (∫ t in (2 : Real)..B,
        Chebyshev.theta t / (t * Real.log t ^ 2)) -
      (∫ t in (2 : Real)..A,
        Chebyshev.theta t / (t * Real.log t ^ 2)) =
      ∫ t in A..B,
        Chebyshev.theta t / (t * Real.log t ^ 2) := by
  have hleft : IntervalIntegrable
      (fun t : Real => Chebyshev.theta t / (t * Real.log t ^ 2))
      volume 2 A := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hA]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq A
  have hright :=
    intervalIntegrable_fourFivePrimeCountingThetaKernel hA hAB
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals hleft hright
  linarith

/-- Exact two-endpoint prime-counting identity.  Its left side is the
prime-counting increment minus the logarithmic-integral increment, and every
term on the right contains the genuine theta error. -/
theorem fourFivePrimeCounting_sub_logIntegralIncrement_eq_thetaError
    {A B : Real} (hA : 2 <= A) (hAB : A <= B) :
    ((Nat.primeCounting ⌊B⌋₊ : Real) -
        (Nat.primeCounting ⌊A⌋₊ : Real)) -
        fourFiveLogIntegralIncrement A B =
      thetaError B / Real.log B - thetaError A / Real.log A +
        ∫ t in A..B, fourFivePrimeCountingErrorKernel t := by
  have hB2 : 2 <= B := hA.trans hAB
  have hcountB := Chebyshev.primeCounting_eq_theta_div_log_add_integral hB2
  have hcountA := Chebyshev.primeCounting_eq_theta_div_log_add_integral hA
  have hthetaSub := integral_fourFivePrimeCountingThetaKernel_sub hA hAB
  have htheta :=
    intervalIntegrable_fourFivePrimeCountingThetaKernel hA hAB
  have hmain :=
    intervalIntegrable_fourFivePrimeCountingMainKernel hA hAB
  have herr :=
    intervalIntegrable_fourFivePrimeCountingErrorKernel hA hAB
  have hsplit :
      (∫ t in A..B,
          Chebyshev.theta t / (t * Real.log t ^ 2)) =
        (∫ t in A..B, 1 / Real.log t ^ 2) +
          ∫ t in A..B, fourFivePrimeCountingErrorKernel t := by
    rw [← intervalIntegral.integral_add hmain herr]
    apply intervalIntegral.integral_congr
    intro t ht
    exact fourFivePrimeCountingThetaKernel_eq_main_add_error (by
      rw [uIcc_of_le hAB] at ht
      linarith [hA, ht.1])
  have hA0 : A ≠ 0 := by linarith
  have hB0 : B ≠ 0 := by linarith
  have hlogA0 : Real.log A ≠ 0 :=
    ne_of_gt (Real.log_pos (by linarith))
  have hlogB0 : Real.log B ≠ 0 :=
    ne_of_gt (Real.log_pos (by linarith))
  rw [hcountB, hcountA]
  unfold fourFiveLogIntegralIncrement
  calc
    (Chebyshev.theta B / Real.log B +
          (∫ t in (2 : Real)..B,
            Chebyshev.theta t / (t * Real.log t ^ 2))) -
        (Chebyshev.theta A / Real.log A +
          ∫ t in (2 : Real)..A,
            Chebyshev.theta t / (t * Real.log t ^ 2)) -
        (B / Real.log B - A / Real.log A +
          ∫ t in A..B, 1 / Real.log t ^ 2) =
      Chebyshev.theta B / Real.log B -
        Chebyshev.theta A / Real.log A +
        ((∫ t in (2 : Real)..B,
            Chebyshev.theta t / (t * Real.log t ^ 2)) -
          ∫ t in (2 : Real)..A,
            Chebyshev.theta t / (t * Real.log t ^ 2)) -
        (B / Real.log B - A / Real.log A +
          ∫ t in A..B, 1 / Real.log t ^ 2) := by ring
    _ = Chebyshev.theta B / Real.log B -
        Chebyshev.theta A / Real.log A +
        (∫ t in A..B,
          Chebyshev.theta t / (t * Real.log t ^ 2)) -
        (B / Real.log B - A / Real.log A +
          ∫ t in A..B, 1 / Real.log t ^ 2) := by rw [hthetaSub]
    _ = _ := by
      rw [hsplit]
      unfold thetaError
      field_simp [hA0, hB0, hlogA0, hlogB0]; ring



private lemma abs_fourFivePrimeCountingErrorKernel_le
    {A B C t : Real} (hA : 3 <= A) (_hAB : A <= B)
    (hC : 0 <= C) (ht : t ∈ Icc A B)
    (hTheta : |thetaError t| <= C * t / Real.log t ^ 4) :
    |fourFivePrimeCountingErrorKernel t| <=
      C / Real.log A ^ 5 := by
  have htpos : 0 < t := by linarith [hA, ht.1]
  have hlogApos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogtpos : 0 < Real.log t := Real.log_pos (by linarith [hA, ht.1])
  have hApos : 0 < A := by linarith
  have hlogAt : Real.log A <= Real.log t :=
    Real.log_le_log (by linarith [hA]) ht.1
  have hlogAone : 1 <= Real.log A := by
    have hexp : Real.exp 1 < A := Real.exp_one_lt_three.trans_le hA
    exact ((Real.lt_log_iff_exp_lt hApos).2 hexp).le
  unfold fourFivePrimeCountingErrorKernel
  rw [abs_div, abs_of_pos (mul_pos htpos (sq_pos_of_pos hlogtpos))]
  calc
    |thetaError t| / (t * Real.log t ^ 2) <=
        (C * t / Real.log t ^ 4) /
          (t * Real.log t ^ 2) := by
      exact div_le_div_of_nonneg_right hTheta
        (mul_pos htpos (sq_pos_of_pos hlogtpos)).le
    _ = C / Real.log t ^ 6 := by
      field_simp [ne_of_gt htpos, ne_of_gt hlogtpos]
    _ <= C / Real.log A ^ 6 := by
      exact div_le_div_of_nonneg_left hC
        (pow_pos hlogApos 6) (pow_le_pow_left₀ hlogApos.le hlogAt 6)
    _ <= C / Real.log A ^ 5 := by
      have hpow : Real.log A ^ 5 <= Real.log A ^ 6 := by
        calc
          Real.log A ^ 5 = Real.log A ^ 5 * 1 := by ring
          _ <= Real.log A ^ 5 * Real.log A :=
            mul_le_mul_of_nonneg_left hlogAone (pow_nonneg hlogApos.le 5)
          _ = Real.log A ^ 6 := by ring
      exact div_le_div_of_nonneg_left hC (pow_pos hlogApos 5) hpow

/-- A fourth-log theta error on one interval gives a fifth-log local
prime-counting error.  The factor `B` is the interval-length scale; this is
the form that remains uniform for the moving endpoints in the four/five
chamber. -/
theorem abs_fourFivePrimeCounting_sub_logIntegralIncrement_le
    {A B C : Real} (hA : 3 <= A) (hAB : A <= B) (hC : 0 <= C)
    (hTheta : ∀ t ∈ Icc A B,
      |thetaError t| <= C * t / Real.log t ^ 4) :
    abs (((Nat.primeCounting ⌊B⌋₊ : Real) -
        (Nat.primeCounting ⌊A⌋₊ : Real)) -
        fourFiveLogIntegralIncrement A B) <=
      3 * C * B / Real.log A ^ 5 := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := hApos.trans_le hAB
  have hlogApos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogBpos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlogAB : Real.log A <= Real.log B :=
    Real.log_le_log hApos hAB
  have hThetaA := hTheta A ⟨le_rfl, hAB⟩
  have hThetaB := hTheta B ⟨hAB, le_rfl⟩
  have hAterm :
      |thetaError A / Real.log A| <=
        C * B / Real.log A ^ 5 := by
    rw [abs_div, abs_of_pos hlogApos]
    calc
      |thetaError A| / Real.log A <=
          (C * A / Real.log A ^ 4) / Real.log A := by
        exact div_le_div_of_nonneg_right hThetaA hlogApos.le
      _ = C * A / Real.log A ^ 5 := by
        field_simp [ne_of_gt hApos, ne_of_gt hlogApos]
      _ <= C * B / Real.log A ^ 5 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAB hC)
          (pow_pos hlogApos 5).le
  have hBterm :
      |thetaError B / Real.log B| <=
        C * B / Real.log A ^ 5 := by
    rw [abs_div, abs_of_pos hlogBpos]
    calc
      |thetaError B| / Real.log B <=
          (C * B / Real.log B ^ 4) / Real.log B := by
        exact div_le_div_of_nonneg_right hThetaB hlogBpos.le
      _ = C * B / Real.log B ^ 5 := by
        field_simp [ne_of_gt hBpos, ne_of_gt hlogBpos]
      _ <= C * B / Real.log A ^ 5 := by
        exact div_le_div_of_nonneg_left (mul_nonneg hC hBpos.le)
          (pow_pos hlogApos 5) (pow_le_pow_left₀ hlogApos.le hlogAB 5)
  have hInt :
      |∫ t in A..B, fourFivePrimeCountingErrorKernel t| <=
        C * B / Real.log A ^ 5 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fourFivePrimeCountingErrorKernel)
      (C := C / Real.log A ^ 5)
      (a := A) (b := B) (fun t ht => by
        rw [Real.norm_eq_abs]
        apply abs_fourFivePrimeCountingErrorKernel_le hA hAB hC
        · have ht' := uIoc_subset_uIcc ht
          simpa only [uIcc_of_le hAB] using ht'
        · apply hTheta t
          have ht' := uIoc_subset_uIcc ht
          simpa only [uIcc_of_le hAB] using ht')
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hAB)] at hnorm
    calc
      |∫ t in A..B, fourFivePrimeCountingErrorKernel t| <=
          (C / Real.log A ^ 5) * (B - A) := hnorm
      _ <= (C / Real.log A ^ 5) * B := by
        exact mul_le_mul_of_nonneg_left (by linarith [hA]) (by positivity)
      _ = C * B / Real.log A ^ 5 := by ring
  rw [fourFivePrimeCounting_sub_logIntegralIncrement_eq_thetaError
    (by linarith [hA]) hAB]
  calc
    |thetaError B / Real.log B - thetaError A / Real.log A +
        ∫ t in A..B, fourFivePrimeCountingErrorKernel t| <=
      |thetaError B / Real.log B| +
        |thetaError A / Real.log A| +
        |∫ t in A..B, fourFivePrimeCountingErrorKernel t| := by
      have h1 := abs_add_le
        (thetaError B / Real.log B - thetaError A / Real.log A)
        (∫ t in A..B, fourFivePrimeCountingErrorKernel t)
      have h2 := abs_sub
        (thetaError B / Real.log B) (thetaError A / Real.log A)
      linarith
    _ <= C * B / Real.log A ^ 5 +
        C * B / Real.log A ^ 5 +
        C * B / Real.log A ^ 5 := by linarith
    _ = 3 * C * B / Real.log A ^ 5 := by ring



/-- Unconditional uniform endpoint theorem obtained from the repository's
audited theta-PNT.  One positive constant and one real cutoff work for every
later pair of endpoints. -/
theorem exists_abs_fourFivePrimeCounting_sub_logIntegralIncrement_le :
    ∃ C : Real, 0 < C ∧ ∃ X0 : Real, 3 <= X0 ∧
      forall A B : Real, X0 <= A -> A <= B ->
        abs (((Nat.primeCounting ⌊B⌋₊ : Real) -
            (Nat.primeCounting ⌊A⌋₊ : Real)) -
            fourFiveLogIntegralIncrement A B) <=
          3 * C * B / Real.log A ^ 5 := by
  obtain ⟨C, hC, hbound⟩ :=
    (Erdos390.Full.FriableAsymptotic.theta_error_isBigO_log_power
      (4 : Real)).exists_pos
  rw [Asymptotics.IsBigOWith, Filter.eventually_atTop] at hbound
  obtain ⟨X0, hTheta⟩ := hbound
  refine ⟨C, hC, max X0 3, le_max_right X0 3, ?_⟩
  intro A B hA hAB
  apply abs_fourFivePrimeCounting_sub_logIntegralIncrement_le
    ((le_max_right X0 3).trans hA) hAB hC.le
  intro t ht
  have htX0 : X0 <= t :=
    (le_max_left X0 3).trans (hA.trans ht.1)
  have ht3 : (3 : Real) <= t :=
    (le_max_right X0 3).trans (hA.trans ht.1)
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
  have htarget : 0 <= t / Real.log t ^ ((4 : Nat) : Real) := by positivity
  have hb := hTheta t htX0
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at hb
  calc
    |thetaError t| = |Chebyshev.theta t - t| := rfl
    _ <= C * |t / Real.log t ^ ((4 : Nat) : Real)| := hb
    _ = C * (t / Real.log t ^ ((4 : Nat) : Real)) := by
      rw [abs_of_nonneg htarget]
    _ = C * t / Real.log t ^ 4 := by
      rw [Real.rpow_natCast]
      ring

/-- Unconditional literal `pi-li` endpoint estimate, with one constant and
cutoff uniform in both endpoints. -/
theorem exists_abs_fourFivePrimeCounting_sub_integral_inv_log_le :
    ∃ C : Real, 0 < C ∧ ∃ X0 : Real, 3 <= X0 ∧
      forall A B : Real, X0 <= A -> A <= B ->
        abs (((Nat.primeCounting ⌊B⌋₊ : Real) -
            (Nat.primeCounting ⌊A⌋₊ : Real)) -
            (∫ t in A..B, 1 / Real.log t)) <=
          3 * C * B / Real.log A ^ 5 := by
  obtain ⟨C, hC, X0, hX0, hbound⟩ :=
    exists_abs_fourFivePrimeCounting_sub_logIntegralIncrement_le
  refine ⟨C, hC, X0, hX0, ?_⟩
  intro A B hA hAB
  rw [← fourFiveLogIntegralIncrement_eq_integral_inv_log
    (by linarith [hX0, hA]) hAB]
  exact hbound A B hA hAB

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveOrderedLastPrimeExpansion -/
section


/-!
# Exact last-prime expansion in the four/five chamber

This file exposes the last prime in each ordered layer before any analytic
approximation is made.  The existing finite reduction represents ordered
prime factors by lists.  Here those lists are identified with fixed-length
tuples, a tuple of length `m + 1` is split into its first `m` entries and its
last entry, and the last-entry fibre is identified with the literal prime
interval

`(max y (A / q), B / q]`,  where `q` is the prefix product.

The final theorem applies the uniform `pi-li` endpoint theorem at these exact
moving endpoints and sums its errors.  In particular, no relative estimate
for a short prime interval is used or assumed.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

/-! ## Fixed-length tuples and the existing ordered-list layer -/











/-- The fixed-length tuple set maps exactly onto the ordered-list set used by
the finite rough-chamber reduction. -/
theorem map_fourFiveOrderedPrimeTupleSet_eq_factorLists
    (j y A B : Nat) :
    (fourFiveOrderedPrimeTupleSet j y A B).map
        (fourFiveTupleToListEmbedding j) =
      fourFiveOrderedPrimeFactorLists j y A B := by
  ext l
  constructor
  · intro hl
    rw [Finset.mem_map] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    have hpData := mem_fourFiveOrderedPrimeTupleSet.mp hp
    apply mem_fourFiveOrderedPrimeFactorLists_iff.mpr
    refine ⟨List.length_ofFn, ?_, ?_, ?_⟩
    · change A < (List.ofFn p).prod
      simpa only [List.prod_ofFn] using hpData.1
    · change (List.ofFn p).prod <= B
      simpa only [List.prod_ofFn] using hpData.2.1
    · change ∀ x ∈ List.ofFn p, x.Prime ∧ y < x
      rw [List.forall_mem_ofFn_iff]
      intro i
      exact ⟨(hpData.2.2 i).2.2, (hpData.2.2 i).1⟩
  · intro hl
    have hlData := mem_fourFiveOrderedPrimeFactorLists_iff.mp hl
    obtain ⟨hlength, hA, hB, hprime⟩ := hlData
    subst j
    let p : Fin l.length -> Nat := l.get
    have hprod : (∏ i, p i) = l.prod := by
      rw [← List.prod_ofFn, List.ofFn_get]
    have hp : p ∈ fourFiveOrderedPrimeTupleSet l.length y A B := by
      apply mem_fourFiveOrderedPrimeTupleSet.mpr
      refine ⟨by simpa only [hprod] using hA,
        by simpa only [hprod] using hB, ?_⟩
      intro i
      have hmem : p i ∈ l := List.get_mem l i
      have hq := hprime (p i) hmem
      have hleProd : p i <= l.prod :=
        List.single_le_prod
          (fun x hx => (hprime x hx).1.one_le) (p i) hmem
      exact ⟨hq.2, hleProd.trans hB, hq.1⟩
    apply Finset.mem_map.mpr
    exact ⟨p, hp, List.ofFn_get l⟩

/-- Cardinal form of the tuple/list identification. -/
theorem fourFiveOrderedPrimeTupleSet_card_eq_layerMass
    (j y A B : Nat) :
    (fourFiveOrderedPrimeTupleSet j y A B).card =
      fourFiveOrderedPrimeLayerMass j y A B := by
  rw [← fourFiveOrderedPrimeFactorLists_card]
  rw [← map_fourFiveOrderedPrimeTupleSet_eq_factorLists]
  exact (Finset.card_map _).symm

/-! ## Splitting off the last coordinate -/















/-- Reassembling a split pair by `Fin.snoc` gives exactly the full ordered
tuple set. -/
theorem map_fourFiveLastPrimeSplitSet_eq_tupleSet
    (m y A B : Nat) :
    (fourFiveLastPrimeSplitSet m y A B).map
        (fourFiveSnocEmbedding m) =
      fourFiveOrderedPrimeTupleSet (m + 1) y A B := by
  ext r
  constructor
  · intro hr
    rw [Finset.mem_map] at hr
    obtain ⟨qp, hqp, rfl⟩ := hr
    rcases qp with ⟨q, p⟩
    have hsplit := mem_fourFiveLastPrimeSplitSet.mp hqp
    have hq := mem_fourFiveOrderedPrimePrefixSet.mp hsplit.1
    have hp := mem_fourFiveLastPrimeFiber.mp hsplit.2
    apply mem_fourFiveOrderedPrimeTupleSet.mpr
    change A < (∏ i, (Fin.snoc q p : Fin (m + 1) → Nat) i) ∧
      (∏ i, (Fin.snoc q p : Fin (m + 1) → Nat) i) <= B ∧
        ∀ i, y < (Fin.snoc q p : Fin (m + 1) → Nat) i ∧
          (Fin.snoc q p : Fin (m + 1) → Nat) i <= B ∧
          ((Fin.snoc q p : Fin (m + 1) → Nat) i).Prime
    rw [Fin.prod_snoc]
    refine ⟨hp.2.2.2.1, hp.2.2.2.2, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa using ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · simpa using hq k
  · intro hr
    have hrData := mem_fourFiveOrderedPrimeTupleSet.mp hr
    let q : Fin m -> Nat := Fin.init r
    let p : Nat := r (Fin.last m)
    have hq : q ∈ fourFiveOrderedPrimePrefixSet m y B := by
      apply mem_fourFiveOrderedPrimePrefixSet.mpr
      intro i
      exact hrData.2.2 i.castSucc
    have hp : p ∈ fourFiveLastPrimeFiber q y A B := by
      apply mem_fourFiveLastPrimeFiber.mpr
      have hpCoord := hrData.2.2 (Fin.last m)
      have hprod :
          (∏ i, q i) * p = ∏ i, r i := by
        simpa only [q, p, Fin.init_def] using
          (Fin.prod_univ_castSucc r).symm
      refine ⟨hpCoord.1, hpCoord.2.1, hpCoord.2.2, ?_, ?_⟩
      · rw [hprod]
        exact hrData.1
      · rw [hprod]
        exact hrData.2.1
    apply Finset.mem_map.mpr
    refine ⟨(q, p), mem_fourFiveLastPrimeSplitSet.mpr ⟨hq, hp⟩, ?_⟩
    exact Fin.snoc_init_self r

/-- The split set is the disjoint sum of its literal last-prime fibres. -/
theorem fourFiveLastPrimeSplitSet_card_eq_sum_fibers
    (m y A B : Nat) :
    (fourFiveLastPrimeSplitSet m y A B).card =
      ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
        (fourFiveLastPrimeFiber q y A B).card := by
  have hmaps :
      ((fourFiveLastPrimeSplitSet m y A B :
          Finset ((Fin m -> Nat) × Nat)) : Set ((Fin m -> Nat) × Nat)).MapsTo
        Prod.fst (fourFiveOrderedPrimePrefixSet m y B) := by
    intro qp hqp
    rcases qp with ⟨q, p⟩
    exact (mem_fourFiveLastPrimeSplitSet.mp hqp).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro q hq
  let e : Nat ↪ ((Fin m -> Nat) × Nat) :=
    ⟨fun p => (q, p), by
      intro a b h
      exact congrArg Prod.snd h⟩
  have heq :
      {qp ∈ fourFiveLastPrimeSplitSet m y A B | qp.1 = q} =
        (fourFiveLastPrimeFiber q y A B).map e := by
    ext qp
    rcases qp with ⟨q', p⟩
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hpair, hq'q⟩
      subst q'
      exact ⟨p, (mem_fourFiveLastPrimeSplitSet.mp hpair).2, rfl⟩
    · rintro ⟨p', hp', hpair⟩
      have hfirst : q' = q := congrArg Prod.fst hpair.symm
      have hsecond : p = p' := congrArg Prod.snd hpair.symm
      subst q'
      subst p'
      exact ⟨mem_fourFiveLastPrimeSplitSet.mpr ⟨hq, hp'⟩, rfl⟩
  rw [heq, Finset.card_map]

/-- Exact last-prime cardinal expansion of the existing ordered layer. -/
theorem fourFiveOrderedPrimeLayerMass_eq_sum_lastPrimeFibers
    (m y A B : Nat) :
    fourFiveOrderedPrimeLayerMass (m + 1) y A B =
      ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
        (fourFiveLastPrimeFiber q y A B).card := by
  rw [← fourFiveOrderedPrimeTupleSet_card_eq_layerMass]
  rw [← map_fourFiveLastPrimeSplitSet_eq_tupleSet]
  rw [Finset.card_map]
  exact fourFiveLastPrimeSplitSet_card_eq_sum_fibers m y A B

/-! ## Every last-prime fibre is an exact clipped prime interval -/





theorem fourFiveLastPrimeFiber_eq_primeInterval
    {m y A B : Nat} {q : Fin m -> Nat}
    (hqpos : 0 < ∏ i, q i) :
    fourFiveLastPrimeFiber q y A B =
      (Finset.Ioc (fourFiveLastPrimeLower q y A)
        (fourFiveLastPrimeUpper q B)).filter Nat.Prime := by
  ext p
  simp only [mem_fourFiveLastPrimeFiber, Finset.mem_filter,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨hy, _hpB, hpPrime, hA, hB⟩
    refine ⟨⟨?_, ?_⟩, hpPrime⟩
    · apply (max_lt_iff).mpr
      refine ⟨hy, ?_⟩
      exact (Nat.div_lt_iff_lt_mul hqpos).mpr (by
        simpa only [mul_comm] using hA)
    · exact (Nat.le_div_iff_mul_le hqpos).mpr (by
        simpa only [mul_comm] using hB)
  · rintro ⟨⟨hlow, hupper⟩, hpPrime⟩
    have hlowerData := (max_lt_iff.mp hlow)
    have hmulUpper : p * (∏ i, q i) <= B :=
      (Nat.le_div_iff_mul_le hqpos).mp hupper
    have hpB : p <= B :=
      (Nat.le_mul_of_pos_right p hqpos).trans hmulUpper
    refine ⟨hlowerData.1, hpB, hpPrime, ?_, ?_⟩
    · have := (Nat.div_lt_iff_lt_mul hqpos).mp hlowerData.2
      simpa only [mul_comm] using this
    · simpa only [mul_comm] using hmulUpper

/-- A prime prefix has positive product. -/
theorem fourFiveOrderedPrimePrefix_prod_pos
    {m y B : Nat} {q : Fin m -> Nat}
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B) :
    0 < ∏ i, q i := by
  apply Finset.prod_pos
  intro i _hi
  exact (mem_fourFiveOrderedPrimePrefixSet.mp hq i).2.2.pos

/-- Cardinality of a nonempty last-prime fibre as a difference of the
prime-counting function. -/
theorem fourFiveLastPrimeFiber_card_eq_primeCounting_sub
    {m y A B : Nat} {q : Fin m -> Nat}
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B)
    (hLU : fourFiveLastPrimeLower q y A <=
      fourFiveLastPrimeUpper q B) :
    (fourFiveLastPrimeFiber q y A B).card =
      Nat.primeCounting (fourFiveLastPrimeUpper q B) -
        Nat.primeCounting (fourFiveLastPrimeLower q y A) := by
  rw [fourFiveLastPrimeFiber_eq_primeInterval
    (fourFiveOrderedPrimePrefix_prod_pos hq)]
  exact Erdos390.WholePaper.SafePrimeCounting.prime_Ioc_card_eq_primeCounting_sub hLU

/-! ## Applying the endpoint theorem fibrewise -/

















end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveReciprocalPrimeBV -/
section


/-!
# Reciprocal-prime bounded-variation transfer for the four/five chamber

This file turns the audited two-endpoint Mertens estimate in
`PrimeBandQuadrature` into a finite signed-measure statement that can be
iterated in the ordered-prime mixture.

On every integer cell `(m-1,m]` we subtract the continuum mass

`log(log m) - log(log (m-1))`

from the actual reciprocal-prime atom.  The prefix of this signed cell
measure is exactly the two-endpoint reciprocal-prime discrepancy.  Finite
Abel summation then bounds its pairing with an arbitrary sequence by the
uniform discrepancy times the right-endpoint value plus the sequence's
discrete variation.  No smoothness hypothesis and no new analytic axiom are
used.
-/

open scoped BigOperators

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open Erdos390.Full.PrimeSums
open Erdos390.Full.PrimeBandQuadrature























theorem fourFiveReciprocalBVSafeCutoff_ge_uniformCutoff :
    fullReciprocalSumUniformCutoff <=
      fourFiveReciprocalBVSafeCutoff :=
  le_max_left _ _

theorem fourFiveReciprocalBVSafeCutoff_ge_two :
    2 <= fourFiveReciprocalBVSafeCutoff :=
  le_max_right _ _

/-- Summing the integer atoms through `n` gives the repository's literal
full reciprocal-prime sum. -/
theorem sum_range_fourFiveReciprocalPrimeAtom (n : Nat) :
    (∑ m ∈ Finset.range (n + 1), fourFiveReciprocalPrimeAtom m) =
      fullReciprocalSum n := by
  unfold fourFiveReciprocalPrimeAtom
    Erdos390.Full.PrimeSums.fullReciprocalSum
    Erdos390.Full.PrimeSums.primesUpTo
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, hp⟩
      exact ⟨⟨Nat.zero_le m, by omega⟩, hp⟩
    · rintro ⟨⟨_hm0, hmn⟩, hp⟩
      exact ⟨by omega, hp⟩
  · intro m _hm
    rfl

private theorem sum_range_anchored_eq_sub
    (f : Nat -> Real) {A n : Nat} (hAn : A <= n) :
    (∑ m ∈ Finset.range (n + 1), if A < m then f m else 0) =
      (∑ m ∈ Finset.range (n + 1), f m) -
        ∑ m ∈ Finset.range (A + 1), f m := by
  have hsubset : Finset.range (A + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  have hfilter :
      (Finset.range (n + 1)).filter (fun m => A < m) =
        Finset.range (n + 1) \ Finset.range (A + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    omega
  rw [← Finset.sum_filter, hfilter]
  exact (eq_sub_iff_add_eq).2 (Finset.sum_sdiff hsubset (f := f))

/-- The anchored actual-prime atoms have the expected two-endpoint mass. -/
theorem sum_range_fourFiveAnchoredReciprocalPrimeAtom
    {A n : Nat} (hAn : A <= n) :
    (∑ m ∈ Finset.range (n + 1),
        fourFiveAnchoredReciprocalPrimeAtom A m) =
      fullReciprocalSum n - fullReciprocalSum A := by
  unfold fourFiveAnchoredReciprocalPrimeAtom
  rw [sum_range_anchored_eq_sub fourFiveReciprocalPrimeAtom hAn,
    sum_range_fourFiveReciprocalPrimeAtom,
    sum_range_fourFiveReciprocalPrimeAtom]

/-- The continuum cell atoms telescope exactly to the log-log increment. -/
theorem sum_range_fourFiveAnchoredLogLogCellAtom
    {A n : Nat} (hAn : A <= n) :
    (∑ m ∈ Finset.range (n + 1),
        fourFiveAnchoredLogLogCellAtom A m) =
      fourFiveLogLogPrimitive n - fourFiveLogLogPrimitive A := by
  induction n with
  | zero =>
      have hA0 : A = 0 := Nat.eq_zero_of_le_zero hAn
      subst A
      simp [fourFiveAnchoredLogLogCellAtom]
  | succ n ih =>
      by_cases hAn' : A <= n
      · rw [Finset.sum_range_succ, ih hAn']
        have hAlt : A < n + 1 := by omega
        simp only [fourFiveAnchoredLogLogCellAtom, if_pos hAlt,
          Nat.add_sub_cancel]
        ring
      · have hAeq : A = n + 1 := by omega
        subst A
        rw [sub_self]
        apply Finset.sum_eq_zero
        intro m hm
        unfold fourFiveAnchoredLogLogCellAtom
        rw [if_neg]
        have hmle : m <= n + 1 := by
          have hm' := Finset.mem_range.mp hm
          omega
        omega

/-- Prefixes of the signed cell measure are exactly the reciprocal-prime
two-endpoint discrepancy. -/
theorem sum_range_fourFiveReciprocalPrimeSignedCell
    {A n : Nat} (hAn : A <= n) :
    (∑ m ∈ Finset.range (n + 1),
        fourFiveReciprocalPrimeSignedCell A m) =
      fourFiveReciprocalPrimeDiscrepancy A n := by
  unfold fourFiveReciprocalPrimeSignedCell
  rw [Finset.sum_sub_distrib,
    sum_range_fourFiveAnchoredReciprocalPrimeAtom hAn,
    sum_range_fourFiveAnchoredLogLogCellAtom hAn]
  rfl



/-- Exact finite Abel identity for a centered prefix measure. -/
theorem fourFiveFiniteBV_by_parts
    (c f : Nat -> Real) {A Y : Nat} (hAY : A < Y)
    (hprefixA : ∑ m ∈ Finset.range (A + 1), c m = 0) :
    (∑ m ∈ Finset.Ioc A Y, f m * c m) =
      f Y * (∑ m ∈ Finset.range (Y + 1), c m) -
        ∑ m ∈ Finset.Ioc A (Y - 1),
          (f (m + 1) - f m) *
            (∑ k ∈ Finset.range (m + 1), c k) := by
  have habel := Finset.sum_Ioc_by_parts f c hAY
  simp only [smul_eq_mul] at habel
  rw [hprefixA, mul_zero, sub_zero] at habel
  exact habel

/-- A uniformly bounded centered prefix measure pairs with every sequence at
most its prefix bound times right-endpoint-plus-variation. -/
theorem abs_sum_Ioc_mul_le_prefixBound_mul_rightDiscreteBVNorm
    (c f : Nat -> Real) {A Y : Nat} {E : Real}
    (hAY : A <= Y) (hE : 0 <= E)
    (hprefixA : ∑ m ∈ Finset.range (A + 1), c m = 0)
    (hprefix : ∀ m ∈ Finset.Icc A Y,
      |(∑ k ∈ Finset.range (m + 1), c k)| <= E) :
    |(∑ m ∈ Finset.Ioc A Y, f m * c m)| <=
      E * fourFiveRightDiscreteBVNorm f A Y := by
  by_cases hEq : A = Y
  · subst Y
    have hvarNonneg : 0 <= fourFiveRightDiscreteBVNorm f A A := by
      unfold fourFiveRightDiscreteBVNorm
      positivity
    simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    exact mul_nonneg hE hvarNonneg
  have hlt : A < Y := lt_of_le_of_ne hAY hEq
  rw [fourFiveFiniteBV_by_parts c f hlt hprefixA]
  calc
    |f Y * (∑ m ∈ Finset.range (Y + 1), c m) -
        ∑ m ∈ Finset.Ioc A (Y - 1),
          (f (m + 1) - f m) *
            (∑ k ∈ Finset.range (m + 1), c k)| <=
      |f Y * (∑ m ∈ Finset.range (Y + 1), c m)| +
        |∑ m ∈ Finset.Ioc A (Y - 1),
          (f (m + 1) - f m) *
            (∑ k ∈ Finset.range (m + 1), c k)| := abs_sub _ _
    _ <= |f Y| * E +
        ∑ m ∈ Finset.Ioc A (Y - 1),
          |f (m + 1) - f m| * E := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hprefix Y (Finset.mem_Icc.mpr ⟨hAY, le_rfl⟩))
          (abs_nonneg _)
      · calc
          |∑ m ∈ Finset.Ioc A (Y - 1),
              (f (m + 1) - f m) *
                (∑ k ∈ Finset.range (m + 1), c k)| <=
            ∑ m ∈ Finset.Ioc A (Y - 1),
              |(f (m + 1) - f m) *
                (∑ k ∈ Finset.range (m + 1), c k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ <= ∑ m ∈ Finset.Ioc A (Y - 1),
              |f (m + 1) - f m| * E := by
            apply Finset.sum_le_sum
            intro m hm
            rw [abs_mul]
            apply mul_le_mul_of_nonneg_left
              (hprefix m (Finset.mem_Icc.mpr (by
                have hm' := Finset.mem_Ioc.mp hm
                constructor
                · exact hm'.1.le
                · omega)))
              (abs_nonneg _)
    _ = E * fourFiveRightDiscreteBVNorm f A Y := by
      unfold fourFiveRightDiscreteBVNorm
      rw [← Finset.sum_mul]
      ring

/-- Uniform cumulative reciprocal-prime discrepancy at every natural
endpoint beyond the safe cutoff. -/
theorem abs_fourFiveReciprocalPrimeDiscrepancy_le_uniform
    {A Y : Nat} (hA : fourFiveReciprocalBVSafeCutoff <= A)
    (hAY : A <= Y) :
    |fourFiveReciprocalPrimeDiscrepancy A Y| <=
      5 * fullReciprocalSumUniformConstant /
        Real.log (A : Real) ^ 3 := by
  unfold fourFiveReciprocalPrimeDiscrepancy fourFiveLogLogPrimitive
  exact fullReciprocalSumUniform_bound A Y
    (fourFiveReciprocalBVSafeCutoff_ge_uniformCutoff.trans hA) hAY

/-- Unconditional reciprocal-prime bounded-variation transfer.  The same
constant and cutoff work for every interval and every real-valued sequence;
only the displayed discrete BV norm of the sequence remains. -/
theorem abs_fourFiveReciprocalPrimeBVDefect_le_uniform
    (f : Nat -> Real) {A Y : Nat}
    (hA : fourFiveReciprocalBVSafeCutoff <= A) (hAY : A <= Y) :
    |fourFiveReciprocalPrimeBVDefect f A Y| <=
      (5 * fullReciprocalSumUniformConstant /
          Real.log (A : Real) ^ 3) *
        fourFiveRightDiscreteBVNorm f A Y := by
  have hA2 : 2 <= A :=
    fourFiveReciprocalBVSafeCutoff_ge_two.trans hA
  have hlogApos : 0 < Real.log (A : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hE :
      0 <= 5 * fullReciprocalSumUniformConstant /
        Real.log (A : Real) ^ 3 := by
    exact div_nonneg
      (mul_nonneg (by norm_num) fullReciprocalSumUniformConstant_pos.le)
      (pow_nonneg hlogApos.le 3)
  apply abs_sum_Ioc_mul_le_prefixBound_mul_rightDiscreteBVNorm
    (fourFiveReciprocalPrimeSignedCell A) f hAY hE
  · rw [sum_range_fourFiveReciprocalPrimeSignedCell (A := A)
      (n := A) le_rfl]
    simp [fourFiveReciprocalPrimeDiscrepancy]
  · intro m hm
    rw [sum_range_fourFiveReciprocalPrimeSignedCell
      (A := A) (n := m) (Finset.mem_Icc.mp hm).1]
    exact abs_fourFiveReciprocalPrimeDiscrepancy_le_uniform hA
      (Finset.mem_Icc.mp hm).1



end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveProductMeasureTelescope -/
section


/-!
# The finite product-measure telescope in the four/five chamber

The ordered-prime argument replaces at most three reciprocal-prime
coordinates by their continuum log-log cell masses.  This file carries out
that replacement literally on the finite cell set `(A,Y]`.

There are two separate ingredients.

* `fourFiveFiniteProductOne/Two/Three` record the one-, two-, and
  three-coordinate product pairings.  Their subtraction identities are
  purely algebraic telescopes.
* The specializations to reciprocal-prime and log-log cell weights identify
  every telescope summand with the one-dimensional BV defect proved in
  `BankPaperFourFiveReciprocalPrimeBV`.  Absolute outer mass and discrete BV
  norms then give the losses `M^0`, `M^1`, and `M^2` for one, two, and three
  coordinates respectively.

No independence, positivity, smoothness, or analytic hypothesis is hidden in
the telescope identities.  The quantitative theorems ask only for the
displayed finite mass and conditional discrete-BV bounds.
-/

open scoped BigOperators

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open Erdos390.Full.PrimeBandQuadrature

/-! ## Generic finite product pairings and exact telescopes -/







/-- The one-coordinate product difference is one signed replacement. -/
theorem fourFiveFiniteProductOne_sub
    {ι : Type*} (S : Finset ι) (a b : ι -> Real)
    (K : ι -> Real) :
    fourFiveFiniteProductOne S a K -
        fourFiveFiniteProductOne S b K =
      ∑ i ∈ S, (a i - b i) * K i := by
  unfold fourFiveFiniteProductOne
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- The literal two-term telescope replacing the first coordinate and then
the second coordinate. -/
theorem fourFiveFiniteProductTwo_sub
    {ι : Type*} (S : Finset ι) (a b : ι -> Real)
    (K : ι -> ι -> Real) :
    fourFiveFiniteProductTwo S a K -
        fourFiveFiniteProductTwo S b K =
      (∑ i ∈ S, (a i - b i) *
        (∑ j ∈ S, a j * K i j)) +
      ∑ i ∈ S, b i *
        (∑ j ∈ S, (a j - b j) * K i j) := by
  unfold fourFiveFiniteProductTwo
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i ∈ S,
        (a i * (∑ j ∈ S, a j * K i j) -
          b i * (∑ j ∈ S, b j * K i j))) =
        ∑ i ∈ S,
          ((a i - b i) * (∑ j ∈ S, a j * K i j) +
            b i * ((∑ j ∈ S, a j * K i j) -
              ∑ j ∈ S, b j * K i j)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = ∑ i ∈ S,
          ((a i - b i) * (∑ j ∈ S, a j * K i j) +
            b i * (∑ j ∈ S, (a j - b j) * K i j)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      congr 1
      rw [← Finset.sum_sub_distrib]
      apply congrArg (fun z : Real => b i * z)
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = (∑ i ∈ S, (a i - b i) *
          (∑ j ∈ S, a j * K i j)) +
        ∑ i ∈ S, b i *
          (∑ j ∈ S, (a j - b j) * K i j) :=
      Finset.sum_add_distrib



/-! ## Two elementary norm ledgers -/

/-- A finite outer measure of absolute mass at most `M` carries a uniformly
bounded family at cost `M`. -/
theorem abs_fourFiveFiniteWeightedSum_le_mass_mul
    {ι : Type*} (S : Finset ι) (w g : ι -> Real)
    {M R : Real} (hmass : (∑ i ∈ S, |w i|) <= M)
    (hR : ∀ i ∈ S, |g i| <= R) (hR0 : 0 <= R) :
    |∑ i ∈ S, w i * g i| <= M * R := by
  calc
    |∑ i ∈ S, w i * g i| <=
        ∑ i ∈ S, |w i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |w i| * |g i| := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [abs_mul]
    _ <= ∑ i ∈ S, |w i| * R := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hR i hi) (abs_nonneg _)
    _ = (∑ i ∈ S, |w i|) * R := by
      rw [Finset.sum_mul]
    _ <= M * R := mul_le_mul_of_nonneg_right hmass hR0

/-- Discrete right-BV is subadditive under a finite weighted family.  This
is the finite analogue of integrating conditional BV norms against total
variation. -/
theorem fourFiveRightDiscreteBVNorm_finiteWeightedFamily_le
    {ι : Type*} (S : Finset ι) (w : ι -> Real)
    (f : ι -> Nat -> Real) {A Y : Nat} {V : Real}
    (hV : ∀ i ∈ S,
      fourFiveRightDiscreteBVNorm (f i) A Y <= V)
    (_hV0 : 0 <= V) :
    fourFiveRightDiscreteBVNorm
        (fun n => ∑ i ∈ S, w i * f i n) A Y <=
      (∑ i ∈ S, |w i|) * V := by
  let D : Finset Nat := Finset.Ioc A (Y - 1)
  have hendpoint :
      |∑ i ∈ S, w i * f i Y| <=
        ∑ i ∈ S, |w i| * |f i Y| := by
    calc
      |∑ i ∈ S, w i * f i Y| <=
          ∑ i ∈ S, |w i * f i Y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, |w i| * |f i Y| := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [abs_mul]
  have hvariation :
      (∑ m ∈ D,
          |(∑ i ∈ S, w i * f i (m + 1)) -
            ∑ i ∈ S, w i * f i m|) <=
        ∑ m ∈ D,
          ∑ i ∈ S, |w i| * |f i (m + 1) - f i m| := by
    apply Finset.sum_le_sum
    intro m _hm
    have hdiff :
        (∑ i ∈ S, w i * f i (m + 1)) -
            ∑ i ∈ S, w i * f i m =
          ∑ i ∈ S, w i * (f i (m + 1) - f i m) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [hdiff]
    calc
      |∑ i ∈ S, w i * (f i (m + 1) - f i m)| <=
          ∑ i ∈ S, |w i * (f i (m + 1) - f i m)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, |w i| * |f i (m + 1) - f i m| := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [abs_mul]
  unfold fourFiveRightDiscreteBVNorm
  change
    |∑ i ∈ S, w i * f i Y| +
        ∑ m ∈ D,
          |(∑ i ∈ S, w i * f i (m + 1)) -
            ∑ i ∈ S, w i * f i m| <=
      (∑ i ∈ S, |w i|) * V
  calc
    |∑ i ∈ S, w i * f i Y| +
        ∑ m ∈ D,
          |(∑ i ∈ S, w i * f i (m + 1)) -
            ∑ i ∈ S, w i * f i m| <=
        (∑ i ∈ S, |w i| * |f i Y|) +
          ∑ m ∈ D,
            ∑ i ∈ S, |w i| * |f i (m + 1) - f i m| :=
      add_le_add hendpoint hvariation
    _ = ∑ i ∈ S, |w i| *
          (|f i Y| +
            ∑ m ∈ D, |f i (m + 1) - f i m|) := by
      simp_rw [mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    _ <= ∑ i ∈ S, |w i| * V := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact hV i hi
    _ = (∑ i ∈ S, |w i|) * V := by
      rw [Finset.sum_mul]

/-- The preceding BV ledger with an externally supplied mass bound. -/
theorem fourFiveRightDiscreteBVNorm_finiteWeightedFamily_le_mass_mul
    {ι : Type*} (S : Finset ι) (w : ι -> Real)
    (f : ι -> Nat -> Real) {A Y : Nat} {M V : Real}
    (hmass : (∑ i ∈ S, |w i|) <= M)
    (hV : ∀ i ∈ S,
      fourFiveRightDiscreteBVNorm (f i) A Y <= V)
    (hV0 : 0 <= V) :
    fourFiveRightDiscreteBVNorm
        (fun n => ∑ i ∈ S, w i * f i n) A Y <= M * V := by
  exact (fourFiveRightDiscreteBVNorm_finiteWeightedFamily_le
    S w f hV hV0).trans
      (mul_le_mul_of_nonneg_right hmass hV0)

/-! ## Reciprocal-prime specialization -/



theorem fourFiveReciprocalBVError_pos
    {A : Nat} (hA : fourFiveReciprocalBVSafeCutoff <= A) :
    0 < fourFiveReciprocalBVError A := by
  have hA2 : 2 <= A :=
    fourFiveReciprocalBVSafeCutoff_ge_two.trans hA
  have hlogA : 0 < Real.log (A : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  unfold fourFiveReciprocalBVError
  exact div_pos
    (mul_pos (by norm_num) fullReciprocalSumUniformConstant_pos)
    (pow_pos hlogA 3)













/-- Exact one-coordinate reciprocal-prime/log-log telescope. -/
theorem fourFiveActualReciprocalProductOne_sub_continuum
    (K : Nat -> Real) (A Y : Nat) :
    fourFiveActualReciprocalProductOne K A Y -
      fourFiveContinuumLogLogProductOne K A Y =
      fourFiveReciprocalPrimeBVDefect K A Y := by
  unfold fourFiveActualReciprocalProductOne
    fourFiveContinuumLogLogProductOne
  rw [fourFiveFiniteProductOne_sub]
  unfold
    fourFiveReciprocalPrimeBVDefect
    fourFiveReciprocalPrimeSignedCell
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- Exact two-coordinate telescope, displayed as two applications of the
one-dimensional signed-cell functional. -/
theorem fourFiveActualReciprocalProductTwo_sub_continuum
    (K : Nat -> Nat -> Real) (A Y : Nat) :
    fourFiveActualReciprocalProductTwo K A Y -
        fourFiveContinuumLogLogProductTwo K A Y =
      fourFiveReciprocalPrimeBVDefect
        (fun i => ∑ j ∈ Finset.Ioc A Y,
          fourFiveAnchoredReciprocalPrimeAtom A j * K i j) A Y +
      ∑ i ∈ Finset.Ioc A Y,
        fourFiveAnchoredLogLogCellAtom A i *
          fourFiveReciprocalPrimeBVDefect (K i) A Y := by
  unfold fourFiveActualReciprocalProductTwo
    fourFiveContinuumLogLogProductTwo
  rw [fourFiveFiniteProductTwo_sub]
  unfold
    fourFiveReciprocalPrimeBVDefect
    fourFiveReciprocalPrimeSignedCell
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _hi
    ring
  · apply Finset.sum_congr rfl
    intro i _hi
    apply congrArg (fun z : Real =>
      fourFiveAnchoredLogLogCellAtom A i * z)
    apply Finset.sum_congr rfl
    intro j _hj
    ring



/-! ## Quantitative one-, two-, and three-coordinate transfer -/

/-- One-coordinate product transfer. -/
theorem abs_fourFiveActualReciprocalProductOne_sub_continuum_le
    (K : Nat -> Real) {A Y : Nat} {V : Real}
    (hA : fourFiveReciprocalBVSafeCutoff <= A) (hAY : A <= Y)
    (hV : fourFiveRightDiscreteBVNorm K A Y <= V) :
    |fourFiveActualReciprocalProductOne K A Y -
        fourFiveContinuumLogLogProductOne K A Y| <=
      fourFiveReciprocalBVError A * V := by
  rw [fourFiveActualReciprocalProductOne_sub_continuum]
  exact (abs_fourFiveReciprocalPrimeBVDefect_le_uniform K hA hAY).trans
    (mul_le_mul_of_nonneg_left hV
      (fourFiveReciprocalBVError_pos hA).le)

/-- Two-coordinate product transfer.  Every one-variable conditional kernel
has right-BV norm at most `V`, and both untouched measures have absolute mass
at most `M`. -/
theorem abs_fourFiveActualReciprocalProductTwo_sub_continuum_le
    (K : Nat -> Nat -> Real) {A Y : Nat} {M V : Real}
    (hA : fourFiveReciprocalBVSafeCutoff <= A) (hAY : A <= Y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc A Y,
        |fourFiveAnchoredReciprocalPrimeAtom A i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc A Y,
        |fourFiveAnchoredLogLogCellAtom A i|) <= M)
    (hVfirst : ∀ j ∈ Finset.Ioc A Y,
      fourFiveRightDiscreteBVNorm (fun i => K i j) A Y <= V)
    (hVsecond : ∀ i ∈ Finset.Ioc A Y,
      fourFiveRightDiscreteBVNorm (K i) A Y <= V)
    (hV0 : 0 <= V) :
    |fourFiveActualReciprocalProductTwo K A Y -
        fourFiveContinuumLogLogProductTwo K A Y| <=
      2 * fourFiveReciprocalBVError A * M * V := by
  let S : Finset Nat := Finset.Ioc A Y
  let E : Real := fourFiveReciprocalBVError A
  have hE0 : 0 <= E := (fourFiveReciprocalBVError_pos hA).le
  have hM0 : 0 <= M := by
    exact (Finset.sum_nonneg fun i _hi => abs_nonneg
      (fourFiveAnchoredReciprocalPrimeAtom A i)).trans hactualMass
  have hfirstNorm :
      fourFiveRightDiscreteBVNorm
          (fun i => ∑ j ∈ S,
            fourFiveAnchoredReciprocalPrimeAtom A j * K i j) A Y <=
        M * V := by
    apply fourFiveRightDiscreteBVNorm_finiteWeightedFamily_le_mass_mul
      S (fourFiveAnchoredReciprocalPrimeAtom A)
        (fun j i => K i j) hactualMass
    · exact hVfirst
    · exact hV0
  have hfirst :
      |fourFiveReciprocalPrimeBVDefect
        (fun i => ∑ j ∈ S,
          fourFiveAnchoredReciprocalPrimeAtom A j * K i j) A Y| <=
        E * (M * V) := by
    exact (abs_fourFiveReciprocalPrimeBVDefect_le_uniform _ hA hAY).trans
      (mul_le_mul_of_nonneg_left hfirstNorm hE0)
  have hinner : ∀ i ∈ S,
      |fourFiveReciprocalPrimeBVDefect (K i) A Y| <= E * V := by
    intro i hi
    exact (abs_fourFiveReciprocalPrimeBVDefect_le_uniform (K i) hA hAY).trans
      (mul_le_mul_of_nonneg_left (hVsecond i hi) hE0)
  have hsecond :
      |∑ i ∈ S, fourFiveAnchoredLogLogCellAtom A i *
          fourFiveReciprocalPrimeBVDefect (K i) A Y| <=
        M * (E * V) := by
    exact abs_fourFiveFiniteWeightedSum_le_mass_mul S
      (fourFiveAnchoredLogLogCellAtom A)
      (fun i => fourFiveReciprocalPrimeBVDefect (K i) A Y)
      hcontinuumMass hinner (mul_nonneg hE0 hV0)
  rw [fourFiveActualReciprocalProductTwo_sub_continuum]
  calc
    |fourFiveReciprocalPrimeBVDefect
          (fun i => ∑ j ∈ S,
            fourFiveAnchoredReciprocalPrimeAtom A j * K i j) A Y +
        ∑ i ∈ S, fourFiveAnchoredLogLogCellAtom A i *
          fourFiveReciprocalPrimeBVDefect (K i) A Y| <=
        |fourFiveReciprocalPrimeBVDefect
          (fun i => ∑ j ∈ S,
            fourFiveAnchoredReciprocalPrimeAtom A j * K i j) A Y| +
        |∑ i ∈ S, fourFiveAnchoredLogLogCellAtom A i *
          fourFiveReciprocalPrimeBVDefect (K i) A Y| := abs_add_le _ _
    _ <= E * (M * V) + M * (E * V) := add_le_add hfirst hsecond
    _ = 2 * fourFiveReciprocalBVError A * M * V := by
      dsimp [E]
      ring



end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveMovingFaceBV -/
section


/-!
# Moving-face mass and bounded-variation certificates

For fixed values of all but one logarithmic prime coordinate, the simplex
kernel is increasing until the moving face and is zero afterwards.  Its
height is at most one because the omitted last-prime coordinate has
logarithmic size at least one.  Thus its right-endpoint-plus-variation norm
is at most two: at most one unit while increasing and at most one unit for
the unique cutoff jump.

This file proves that finite statement first for an abstract monotone
sequence, then instantiates it for the literal logarithmic moving-face
kernel.  The one-, two-, and three-coordinate kernels are finally fed into
the product-measure telescope with `V = 2`.
-/

open scoped BigOperators

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open Erdos390.Full.PrimeSums

/-! ## A finite one-jump BV lemma -/



/-- The right discrete BV norm only depends on the endpoint and the adjacent
differences appearing in its definition. -/
theorem fourFiveRightDiscreteBVNorm_congr
    {f g : Nat -> Real} {A Y : Nat}
    (hY : f Y = g Y)
    (hstep : ∀ n ∈ Finset.Ioc A (Y - 1),
      f (n + 1) - f n = g (n + 1) - g n) :
    fourFiveRightDiscreteBVNorm f A Y =
      fourFiveRightDiscreteBVNorm g A Y := by
  unfold fourFiveRightDiscreteBVNorm
  rw [hY]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [hstep n hn]



/-! ## The literal logarithmic moving face -/









theorem fourFiveLogCoordinate_mono
    {y a b : Nat} (hy : 2 <= y) (ha : 1 <= a) (hab : a <= b) :
    fourFiveLogCoordinate y a <= fourFiveLogCoordinate y b := by
  have hylog : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have halog : Real.log (a : Real) <= Real.log (b : Real) := by
    apply Real.log_le_log
    · exact_mod_cast (show 0 < a by omega)
    · exact_mod_cast hab
  unfold fourFiveLogCoordinate
  exact (div_le_div_iff_of_pos_right hylog).mpr halog

/-- On `(A,Y]`, membership under the logarithmic face is exactly membership
below the greatest active integer. -/
theorem fourFiveMovingFace_active_iff_le_cutoff
    {A Y y n : Nat} {u c : Real} (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y) :
    (fourFiveLogCoordinate y n < u - c - 1) ↔
      n <= fourFiveMovingFaceCutoff A Y y u c := by
  let P : Nat -> Prop :=
    fun k => A < k ∧ fourFiveLogCoordinate y k < u - c - 1
  let R := Nat.findGreatest P Y
  have hnData := Finset.mem_Ioc.mp hn
  constructor
  · intro hface
    exact Nat.le_findGreatest hnData.2 ⟨hnData.1, hface⟩
  · intro hnR
    have hRpos : 0 < R :=
      lt_of_le_of_lt (Nat.zero_le A) (hnData.1.trans_le hnR)
    have hPR : P R := Nat.findGreatest_of_ne_zero rfl hRpos.ne'
    have hnOne : 1 <= n := by omega
    have hscale := fourFiveLogCoordinate_mono hy hnOne hnR
    exact hscale.trans_lt hPR.2

/-- The literal face kernel agrees on every relevant coordinate with the
single-cutoff sequence built from its monotone extension. -/
theorem fourFiveMovingFaceKernel_eq_cutoffSequence
    {A Y y n : Nat} {u c : Real} (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y) :
    fourFiveMovingFaceKernel A y u c n =
      fourFiveCutoffSequence A
        (fourFiveMovingFaceCutoff A Y y u c)
        (fourFiveMovingFaceMonotoneExtension A Y y u c) n := by
  have hnData := Finset.mem_Ioc.mp hn
  have hiff := fourFiveMovingFace_active_iff_le_cutoff
    (u := u) (c := c) hy hyA hn
  by_cases hface : fourFiveLogCoordinate y n < u - c - 1
  · have hnR := hiff.mp hface
    simp [fourFiveMovingFaceKernel, fourFiveCutoffSequence,
      fourFiveMovingFaceMonotoneExtension, hface, hnData.1, hnR]
  · have hnR : ¬n <= fourFiveMovingFaceCutoff A Y y u c :=
      mt hiff.mpr hface
    simp [fourFiveMovingFaceKernel, fourFiveCutoffSequence,
      hface, hnData.1, hnR]

/-- The frozen reciprocal kernel is increasing and lies in `[0,1]` on the
finite coordinate interval. -/
theorem fourFiveMovingFaceMonotoneExtension_certificate
    {A Y y : Nat} {u c : Real} (hy : 2 <= y) (hyA : y <= A)
    (_hAY : A <= Y)
    (hAR : A <= fourFiveMovingFaceCutoff A Y y u c) :
    (∀ a ∈ Finset.Icc A Y,
      ∀ b ∈ Finset.Icc A Y, a <= b ->
        fourFiveMovingFaceMonotoneExtension A Y y u c a <=
          fourFiveMovingFaceMonotoneExtension A Y y u c b) ∧
    (∀ n ∈ Finset.Icc A Y,
      0 <= fourFiveMovingFaceMonotoneExtension A Y y u c n) ∧
    (∀ n ∈ Finset.Icc A Y,
      fourFiveMovingFaceMonotoneExtension A Y y u c n <= 1) := by
  let R := fourFiveMovingFaceCutoff A Y y u c
  have hAR' : A <= R := hAR
  have hAone : 1 <= A := by omega
  have hRpos : 0 < R := by omega
  have hPR : A < R ∧
      fourFiveLogCoordinate y R < u - c - 1 :=
    Nat.findGreatest_of_ne_zero rfl hRpos.ne'
  have hminBounds : ∀ n ∈ Finset.Icc A Y,
      A <= min n R ∧ min n R <= R := by
    intro n hn
    have hnData := Finset.mem_Icc.mp hn
    exact ⟨le_min hnData.1 hAR', min_le_right _ _⟩
  have hden : ∀ n ∈ Finset.Icc A Y,
      1 <= u - c - fourFiveLogCoordinate y (min n R) := by
    intro n hn
    have hcoord := fourFiveLogCoordinate_mono hy
      (hAone.trans (hminBounds n hn).1) (hminBounds n hn).2
    linarith [hcoord, hPR.2]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    have hminab : min a R <= min b R := min_le_min_right R hab
    have hcoord := fourFiveLogCoordinate_mono hy
      (hAone.trans (hminBounds a ha).1) hminab
    have hdenA : 0 < u - c - fourFiveLogCoordinate y (min a R) :=
      lt_of_lt_of_le zero_lt_one (hden a ha)
    have hdenB : 0 < u - c - fourFiveLogCoordinate y (min b R) :=
      lt_of_lt_of_le zero_lt_one (hden b hb)
    unfold fourFiveMovingFaceMonotoneExtension
    exact (inv_le_inv₀ hdenA hdenB).mpr (by linarith)
  · intro n hn
    unfold fourFiveMovingFaceMonotoneExtension
    exact inv_nonneg.mpr (by linarith [hden n hn])
  · intro n hn
    unfold fourFiveMovingFaceMonotoneExtension
    have hdenPos : 0 <
        u - c - fourFiveLogCoordinate y
          (min n (fourFiveMovingFaceCutoff A Y y u c)) :=
      lt_of_lt_of_le zero_lt_one (hden n hn)
    simpa only [inv_one] using
      (inv_le_inv₀ hdenPos zero_lt_one).mpr (hden n hn)

/-!
The preceding certificate has an irrelevant `R < A` branch: the stopped
sequence is identically zero there.  Splitting that case first gives the
clean unconditional BV statement actually used below.
-/

/-- Every logarithmic moving-face kernel has right discrete BV norm at most
two, uniformly in the moving endpoint and in the conditioned coordinates. -/
theorem fourFiveRightDiscreteBVNorm_movingFace_le_two
    {A Y y : Nat} {u c : Real} (hy : 2 <= y) (hyA : y <= A)
    (hAY : A <= Y) :
    fourFiveRightDiscreteBVNorm
        (fourFiveMovingFaceKernel A y u c) A Y <= 2 := by
  let R := fourFiveMovingFaceCutoff A Y y u c
  let g := fourFiveMovingFaceMonotoneExtension A Y y u c
  by_cases hRA : R < A
  · have hzero : ∀ n ∈ Finset.Ioc A Y,
        fourFiveMovingFaceKernel A y u c n = 0 := by
      intro n hn
      have hiff := fourFiveMovingFace_active_iff_le_cutoff
        (u := u) (c := c) hy hyA hn
      unfold fourFiveMovingFaceKernel
      rw [if_neg]
      intro hactive
      have hnR := hiff.mp hactive.2
      have hnA := (Finset.mem_Ioc.mp hn).1
      omega
    unfold fourFiveRightDiscreteBVNorm
    by_cases hAYeq : A = Y
    · subst Y
      simp [fourFiveMovingFaceKernel]
    · have hAYlt : A < Y := lt_of_le_of_ne hAY hAYeq
      have hYzero := hzero Y (Finset.mem_Ioc.mpr ⟨hAYlt, le_rfl⟩)
      rw [hYzero, abs_zero, zero_add]
      have hsum :
          (∑ n ∈ Finset.Ioc A (Y - 1),
            |fourFiveMovingFaceKernel A y u c (n + 1) -
              fourFiveMovingFaceKernel A y u c n|) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        have hnData := Finset.mem_Ioc.mp hn
        have hnMem : n ∈ Finset.Ioc A Y :=
          Finset.mem_Ioc.mpr ⟨hnData.1, by omega⟩
        have hn1Mem : n + 1 ∈ Finset.Ioc A Y :=
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [hzero n hnMem, hzero (n + 1) hn1Mem]
        simp
      rw [hsum]
      norm_num
  · have hcert := fourFiveMovingFaceMonotoneExtension_certificate
      (u := u) (c := c) hy hyA hAY (le_of_not_gt hRA)
    have hcut := fourFiveRightDiscreteBVNorm_cutoffSequence_le_two
      (R := R) g hAY hcert.1 hcert.2.1 hcert.2.2
    have hnorm :
        fourFiveRightDiscreteBVNorm
            (fourFiveMovingFaceKernel A y u c) A Y =
          fourFiveRightDiscreteBVNorm
            (fourFiveCutoffSequence A R g) A Y := by
      apply fourFiveRightDiscreteBVNorm_congr
      · by_cases hAYeq : A = Y
        · subst Y
          simp [fourFiveMovingFaceKernel, fourFiveCutoffSequence]
        · exact fourFiveMovingFaceKernel_eq_cutoffSequence hy hyA
            (Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hAY hAYeq, le_rfl⟩)
      · intro n hn
        have hnData := Finset.mem_Ioc.mp hn
        have hnMem : n ∈ Finset.Ioc A Y :=
          Finset.mem_Ioc.mpr ⟨hnData.1, by omega⟩
        have hn1Mem : n + 1 ∈ Finset.Ioc A Y :=
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [fourFiveMovingFaceKernel_eq_cutoffSequence hy hyA hnMem,
          fourFiveMovingFaceKernel_eq_cutoffSequence hy hyA hn1Mem]
    rw [hnorm]
    exact hcut

/-! ## Compact reciprocal-mass bounds -/



theorem fourFiveCompactReciprocalMass_pos :
    0 < fourFiveCompactReciprocalMass := by
  unfold fourFiveCompactReciprocalMass
  have hlog : 0 <= Real.log ((24 : Real) / 5) :=
    Real.log_nonneg (by norm_num)
  linarith

theorem fourFiveAnchoredReciprocalPrimeAtom_nonneg
    (A n : Nat) :
    0 <= fourFiveAnchoredReciprocalPrimeAtom A n := by
  unfold fourFiveAnchoredReciprocalPrimeAtom fourFiveReciprocalPrimeAtom
  split_ifs <;> positivity

theorem fourFiveAnchoredLogLogCellAtom_nonneg
    {A n : Nat} (hA : 2 <= A) :
    0 <= fourFiveAnchoredLogLogCellAtom A n := by
  unfold fourFiveAnchoredLogLogCellAtom
  by_cases hAn : A < n
  · rw [if_pos hAn]
    have hnSub : 1 < n - 1 := by omega
    have hsubPos : (0 : Real) < (n - 1 : Nat) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hcastLe : ((n - 1 : Nat) : Real) <= (n : Real) := by
      exact_mod_cast Nat.sub_le n 1
    have hinnerPos : 0 < Real.log ((n - 1 : Nat) : Real) :=
      Real.log_pos (by exact_mod_cast hnSub)
    have hinnerLe :
        Real.log ((n - 1 : Nat) : Real) <= Real.log (n : Real) :=
      Real.log_le_log hsubPos hcastLe
    unfold fourFiveLogLogPrimitive
    exact sub_nonneg.mpr (Real.log_le_log hinnerPos hinnerLe)
  · rw [if_neg hAn]

/-- Exact total actual reciprocal-prime mass on `(A,Y]`. -/
theorem sum_Ioc_fourFiveAnchoredReciprocalPrimeAtom
    {A Y : Nat} (hAY : A <= Y) :
    (∑ n ∈ Finset.Ioc A Y,
      fourFiveAnchoredReciprocalPrimeAtom A n) =
      fullReciprocalSum Y - fullReciprocalSum A := by
  have hsubset : Finset.Ioc A Y ⊆ Finset.range (Y + 1) := by
    intro n hn
    have hnData := Finset.mem_Ioc.mp hn
    exact Finset.mem_range.mpr (by omega)
  have heq :
      (∑ n ∈ Finset.Ioc A Y,
          fourFiveAnchoredReciprocalPrimeAtom A n) =
        ∑ n ∈ Finset.range (Y + 1),
          fourFiveAnchoredReciprocalPrimeAtom A n := by
    apply Finset.sum_subset hsubset
    intro n hnRange hnNot
    have hnY : n <= Y := by
      have := Finset.mem_range.mp hnRange
      omega
    have hnA : n <= A := by
      by_contra hnot
      exact hnNot (Finset.mem_Ioc.mpr ⟨by omega, hnY⟩)
    simp [fourFiveAnchoredReciprocalPrimeAtom, show ¬A < n by omega]
  rw [heq, sum_range_fourFiveAnchoredReciprocalPrimeAtom hAY]

/-- Exact total continuum log-log cell mass on `(A,Y]`. -/
theorem sum_Ioc_fourFiveAnchoredLogLogCellAtom
    {A Y : Nat} (hAY : A <= Y) :
    (∑ n ∈ Finset.Ioc A Y,
      fourFiveAnchoredLogLogCellAtom A n) =
      fourFiveLogLogPrimitive Y - fourFiveLogLogPrimitive A := by
  have hsubset : Finset.Ioc A Y ⊆ Finset.range (Y + 1) := by
    intro n hn
    have hnData := Finset.mem_Ioc.mp hn
    exact Finset.mem_range.mpr (by omega)
  have heq :
      (∑ n ∈ Finset.Ioc A Y,
          fourFiveAnchoredLogLogCellAtom A n) =
        ∑ n ∈ Finset.range (Y + 1),
          fourFiveAnchoredLogLogCellAtom A n := by
    apply Finset.sum_subset hsubset
    intro n hnRange hnNot
    have hnY : n <= Y := by
      have := Finset.mem_range.mp hnRange
      omega
    have hnA : n <= A := by
      by_contra hnot
      exact hnNot (Finset.mem_Ioc.mpr ⟨by omega, hnY⟩)
    simp [fourFiveAnchoredLogLogCellAtom, show ¬A < n by omega]
  rw [heq, sum_range_fourFiveAnchoredLogLogCellAtom hAY]

/-- The absolute actual mass is its two-endpoint reciprocal-prime sum. -/
theorem sum_abs_fourFiveAnchoredReciprocalPrimeAtom
    {A Y : Nat} (hAY : A <= Y) :
    (∑ n ∈ Finset.Ioc A Y,
      |fourFiveAnchoredReciprocalPrimeAtom A n|) =
      fullReciprocalSum Y - fullReciprocalSum A := by
  calc
    (∑ n ∈ Finset.Ioc A Y,
        |fourFiveAnchoredReciprocalPrimeAtom A n|) =
        ∑ n ∈ Finset.Ioc A Y,
          fourFiveAnchoredReciprocalPrimeAtom A n := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [abs_of_nonneg (fourFiveAnchoredReciprocalPrimeAtom_nonneg A n)]
    _ = fullReciprocalSum Y - fullReciprocalSum A :=
      sum_Ioc_fourFiveAnchoredReciprocalPrimeAtom hAY

/-- The absolute continuum-cell mass telescopes to the log-log increment. -/
theorem sum_abs_fourFiveAnchoredLogLogCellAtom
    {A Y : Nat} (hA : 2 <= A) (hAY : A <= Y) :
    (∑ n ∈ Finset.Ioc A Y,
      |fourFiveAnchoredLogLogCellAtom A n|) =
      fourFiveLogLogPrimitive Y - fourFiveLogLogPrimitive A := by
  calc
    (∑ n ∈ Finset.Ioc A Y,
        |fourFiveAnchoredLogLogCellAtom A n|) =
        ∑ n ∈ Finset.Ioc A Y,
          fourFiveAnchoredLogLogCellAtom A n := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [abs_of_nonneg (fourFiveAnchoredLogLogCellAtom_nonneg hA)]
    _ = fourFiveLogLogPrimitive Y - fourFiveLogLogPrimitive A :=
      sum_Ioc_fourFiveAnchoredLogLogCellAtom hAY

/-- Once the log-log span is at most `log 4.8` and the uniform discrepancy
is at most one, both untouched measures have the paper mass cap
`M0 = 1 + log 4.8`. -/
theorem fourFive_actual_and_continuum_mass_le_compact
    {A Y : Nat} (hA : fourFiveReciprocalBVSafeCutoff <= A)
    (hAY : A <= Y)
    (hspan : fourFiveLogLogPrimitive Y - fourFiveLogLogPrimitive A <=
      Real.log ((24 : Real) / 5))
    (herror : fourFiveReciprocalBVError A <= 1) :
    (∑ n ∈ Finset.Ioc A Y,
        |fourFiveAnchoredReciprocalPrimeAtom A n|) <=
        fourFiveCompactReciprocalMass ∧
      (∑ n ∈ Finset.Ioc A Y,
        |fourFiveAnchoredLogLogCellAtom A n|) <=
        fourFiveCompactReciprocalMass := by
  have hA2 : 2 <= A :=
    fourFiveReciprocalBVSafeCutoff_ge_two.trans hA
  have hdisc := abs_fourFiveReciprocalPrimeDiscrepancy_le_uniform hA hAY
  have hactual :
      fullReciprocalSum Y - fullReciprocalSum A <=
        (fourFiveLogLogPrimitive Y - fourFiveLogLogPrimitive A) + 1 := by
    unfold fourFiveReciprocalPrimeDiscrepancy at hdisc
    unfold fourFiveReciprocalBVError at herror
    have hup := le_of_abs_le hdisc
    linarith
  constructor
  · rw [sum_abs_fourFiveAnchoredReciprocalPrimeAtom hAY]
    unfold fourFiveCompactReciprocalMass
    linarith
  · rw [sum_abs_fourFiveAnchoredLogLogCellAtom hA2 hAY]
    unfold fourFiveCompactReciprocalMass
    linarith

/-! ## One, two, and three moving-simplex coordinates -/







theorem fourFiveMovingSimplexKernelTwo_eq_face_first
    {A Y y p q : Nat} {u : Real} (hq : q ∈ Finset.Ioc A Y) :
    fourFiveMovingSimplexKernelTwo A y u p q =
      fourFiveMovingFaceKernel A y u (fourFiveLogCoordinate y q) p := by
  have hqA := (Finset.mem_Ioc.mp hq).1
  unfold fourFiveMovingSimplexKernelTwo fourFiveMovingFaceKernel
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveMovingSimplexKernelTwo_eq_face_second
    {A Y y p q : Nat} {u : Real} (hp : p ∈ Finset.Ioc A Y) :
    fourFiveMovingSimplexKernelTwo A y u p q =
      fourFiveMovingFaceKernel A y u (fourFiveLogCoordinate y p) q := by
  have hpA := (Finset.mem_Ioc.mp hp).1
  unfold fourFiveMovingSimplexKernelTwo fourFiveMovingFaceKernel
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveRightDiscreteBVNorm_movingSimplexTwo_first_le_two
    {A Y y q : Nat} {u : Real} (hy : 2 <= y) (hyA : y <= A)
    (hAY : A <= Y) (hq : q ∈ Finset.Ioc A Y) :
    fourFiveRightDiscreteBVNorm
        (fun p => fourFiveMovingSimplexKernelTwo A y u p q) A Y <= 2 := by
  have heq :
      (fun p => fourFiveMovingSimplexKernelTwo A y u p q) =
        fourFiveMovingFaceKernel A y u (fourFiveLogCoordinate y q) := by
    funext p
    exact fourFiveMovingSimplexKernelTwo_eq_face_first hq
  rw [heq]
  exact fourFiveRightDiscreteBVNorm_movingFace_le_two hy hyA hAY

theorem fourFiveRightDiscreteBVNorm_movingSimplexTwo_second_le_two
    {A Y y p : Nat} {u : Real} (hy : 2 <= y) (hyA : y <= A)
    (hAY : A <= Y) (hp : p ∈ Finset.Ioc A Y) :
    fourFiveRightDiscreteBVNorm
        (fourFiveMovingSimplexKernelTwo A y u p) A Y <= 2 := by
  have heq : fourFiveMovingSimplexKernelTwo A y u p =
      fourFiveMovingFaceKernel A y u (fourFiveLogCoordinate y p) := by
    funext q
    exact fourFiveMovingSimplexKernelTwo_eq_face_second hp
  rw [heq]
  exact fourFiveRightDiscreteBVNorm_movingFace_le_two hy hyA hAY

theorem fourFiveMovingSimplexKernelThree_eq_face_first
    {A Y y p q r : Nat} {u : Real}
    (hq : q ∈ Finset.Ioc A Y) (hr : r ∈ Finset.Ioc A Y) :
    fourFiveMovingSimplexKernelThree A y u p q r =
      fourFiveMovingFaceKernel A y u
        (fourFiveLogCoordinate y q + fourFiveLogCoordinate y r) p := by
  have hqA := (Finset.mem_Ioc.mp hq).1
  have hrA := (Finset.mem_Ioc.mp hr).1
  unfold fourFiveMovingSimplexKernelThree fourFiveMovingFaceKernel
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveMovingSimplexKernelThree_eq_face_second
    {A Y y p q r : Nat} {u : Real}
    (hp : p ∈ Finset.Ioc A Y) (hr : r ∈ Finset.Ioc A Y) :
    fourFiveMovingSimplexKernelThree A y u p q r =
      fourFiveMovingFaceKernel A y u
        (fourFiveLogCoordinate y p + fourFiveLogCoordinate y r) q := by
  have hpA := (Finset.mem_Ioc.mp hp).1
  have hrA := (Finset.mem_Ioc.mp hr).1
  unfold fourFiveMovingSimplexKernelThree fourFiveMovingFaceKernel
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveMovingSimplexKernelThree_eq_face_third
    {A Y y p q r : Nat} {u : Real}
    (hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y) :
    fourFiveMovingSimplexKernelThree A y u p q r =
      fourFiveMovingFaceKernel A y u
        (fourFiveLogCoordinate y p + fourFiveLogCoordinate y q) r := by
  have hpA := (Finset.mem_Ioc.mp hp).1
  have hqA := (Finset.mem_Ioc.mp hq).1
  unfold fourFiveMovingSimplexKernelThree fourFiveMovingFaceKernel
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveRightDiscreteBVNorm_movingSimplexThree_first_le_two
    {A Y y q r : Nat} {u : Real} (hy : 2 <= y) (hyA : y <= A)
    (hAY : A <= Y) (hq : q ∈ Finset.Ioc A Y)
    (hr : r ∈ Finset.Ioc A Y) :
    fourFiveRightDiscreteBVNorm
        (fun p => fourFiveMovingSimplexKernelThree A y u p q r) A Y <= 2 := by
  have heq :
      (fun p => fourFiveMovingSimplexKernelThree A y u p q r) =
        fourFiveMovingFaceKernel A y u
          (fourFiveLogCoordinate y q + fourFiveLogCoordinate y r) := by
    funext p
    exact fourFiveMovingSimplexKernelThree_eq_face_first hq hr
  rw [heq]
  exact fourFiveRightDiscreteBVNorm_movingFace_le_two hy hyA hAY

theorem fourFiveRightDiscreteBVNorm_movingSimplexThree_second_le_two
    {A Y y p r : Nat} {u : Real} (hy : 2 <= y) (hyA : y <= A)
    (hAY : A <= Y) (hp : p ∈ Finset.Ioc A Y)
    (hr : r ∈ Finset.Ioc A Y) :
    fourFiveRightDiscreteBVNorm
        (fun q => fourFiveMovingSimplexKernelThree A y u p q r) A Y <= 2 := by
  have heq :
      (fun q => fourFiveMovingSimplexKernelThree A y u p q r) =
        fourFiveMovingFaceKernel A y u
          (fourFiveLogCoordinate y p + fourFiveLogCoordinate y r) := by
    funext q
    exact fourFiveMovingSimplexKernelThree_eq_face_second hp hr
  rw [heq]
  exact fourFiveRightDiscreteBVNorm_movingFace_le_two hy hyA hAY

theorem fourFiveRightDiscreteBVNorm_movingSimplexThree_third_le_two
    {A Y y p q : Nat} {u : Real} (hy : 2 <= y) (hyA : y <= A)
    (hAY : A <= Y) (hp : p ∈ Finset.Ioc A Y)
    (hq : q ∈ Finset.Ioc A Y) :
    fourFiveRightDiscreteBVNorm
        (fourFiveMovingSimplexKernelThree A y u p q) A Y <= 2 := by
  have heq : fourFiveMovingSimplexKernelThree A y u p q =
      fourFiveMovingFaceKernel A y u
        (fourFiveLogCoordinate y p + fourFiveLogCoordinate y q) := by
    funext r
    exact fourFiveMovingSimplexKernelThree_eq_face_third hp hq
  rw [heq]
  exact fourFiveRightDiscreteBVNorm_movingFace_le_two hy hyA hAY

/-! ## Literal product-telescope instantiations -/

theorem abs_fourFiveMovingSimplexProductOne_sub_continuum_le
    {A Y y : Nat} {u : Real} (hy : 2 <= y) (hyA : y <= A)
    (hA : fourFiveReciprocalBVSafeCutoff <= A) (hAY : A <= Y) :
    |fourFiveActualReciprocalProductOne
        (fourFiveMovingSimplexKernelOne A y u) A Y -
      fourFiveContinuumLogLogProductOne
        (fourFiveMovingSimplexKernelOne A y u) A Y| <=
      2 * fourFiveReciprocalBVError A := by
  have hV : fourFiveRightDiscreteBVNorm
      (fourFiveMovingSimplexKernelOne A y u) A Y <= 2 := by
    exact fourFiveRightDiscreteBVNorm_movingFace_le_two hy hyA hAY
  have h := abs_fourFiveActualReciprocalProductOne_sub_continuum_le
    (fourFiveMovingSimplexKernelOne A y u) hA hAY hV
  simpa [mul_comm] using h

theorem abs_fourFiveMovingSimplexProductTwo_sub_continuum_le
    {A Y y : Nat} {u M : Real} (hy : 2 <= y) (hyA : y <= A)
    (hA : fourFiveReciprocalBVSafeCutoff <= A) (hAY : A <= Y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc A Y,
        |fourFiveAnchoredReciprocalPrimeAtom A i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc A Y,
        |fourFiveAnchoredLogLogCellAtom A i|) <= M) :
    |fourFiveActualReciprocalProductTwo
        (fourFiveMovingSimplexKernelTwo A y u) A Y -
      fourFiveContinuumLogLogProductTwo
        (fourFiveMovingSimplexKernelTwo A y u) A Y| <=
      4 * fourFiveReciprocalBVError A * M := by
  have h := abs_fourFiveActualReciprocalProductTwo_sub_continuum_le
    (fourFiveMovingSimplexKernelTwo A y u) hA hAY
    hactualMass hcontinuumMass
    (fun q hq =>
      fourFiveRightDiscreteBVNorm_movingSimplexTwo_first_le_two
        hy hyA hAY hq)
    (fun p hp =>
      fourFiveRightDiscreteBVNorm_movingSimplexTwo_second_le_two
        hy hyA hAY hp)
    (by norm_num : (0 : Real) <= 2)
  convert h using 1; ring

theorem abs_fourFiveMovingSimplexProductThree_sub_continuum_le
    {A Y y : Nat} {u M : Real} (hy : 2 <= y) (hyA : y <= A)
    (hA : fourFiveReciprocalBVSafeCutoff <= A) (hAY : A <= Y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc A Y,
        |fourFiveAnchoredReciprocalPrimeAtom A i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc A Y,
        |fourFiveAnchoredLogLogCellAtom A i|) <= M) :
    |fourFiveActualReciprocalProductThree
        (fourFiveMovingSimplexKernelThree A y u) A Y -
      fourFiveContinuumLogLogProductThree
        (fourFiveMovingSimplexKernelThree A y u) A Y| <=
      6 * fourFiveReciprocalBVError A * M ^ 2 := by
  have h := abs_fourFiveActualReciprocalProductThree_sub_continuum_le
    (fourFiveMovingSimplexKernelThree A y u) hA hAY
    hactualMass hcontinuumMass
    (fun q hq r hr =>
      fourFiveRightDiscreteBVNorm_movingSimplexThree_first_le_two
        hy hyA hAY hq hr)
    (fun p hp r hr =>
      fourFiveRightDiscreteBVNorm_movingSimplexThree_second_le_two
        hy hyA hAY hp hr)
    (fun p hp q hq =>
      fourFiveRightDiscreteBVNorm_movingSimplexThree_third_le_two
        hy hyA hAY hp hq)
    (by norm_num : (0 : Real) <= 2)
  convert h using 1; ring

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveFixedSimplexKernel -/
section


/-!
# Fixed-simplex kernels for the four/five chamber

For `m = j - 1`, the paper moves the continuum ordered-prime kernel to the
fixed simplex

`Delta_m = {z_i >= 0, sum z_i <= 1}`

by writing `T = u - j` and `s_i = 1 + T z_i`.  The resulting integrand is

`T^m / (prod_i (1 + T z_i) * (1 + T * (1 - sum_i z_i)))`.

This file defines that expression literally for every finite dimension,
proves its parameter derivative, justifies differentiation under the
compact-simplex integral, and packages the four kernels needed in the
ordered mixture.  On `4.1 <= u <= 4.7`, all relevant parameters satisfy
`0 < T < 3`, so every denominator is bounded away from zero.  Compactness
then supplies one common bound for the mixture and its continuous first
derivative.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## The fixed simplex and its rational integrand -/



theorem isClosed_fourFiveClosedSimplex (m : Nat) :
    IsClosed (fourFiveClosedSimplex m) := by
  have hnonneg : IsClosed {z : Fin m -> Real | ∀ i, 0 <= z i} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)
  have hsum : IsClosed {z : Fin m -> Real | (∑ i, z i) <= 1} := by
    exact isClosed_le
      (continuous_finset_sum Finset.univ fun i _hi => continuous_apply i)
      continuous_const
  simpa only [fourFiveClosedSimplex, Set.setOf_and] using hnonneg.inter hsum

theorem fourFiveClosedSimplex_subset_Icc (m : Nat) :
    fourFiveClosedSimplex m ⊆
      Set.Icc (0 : Fin m -> Real) (1 : Fin m -> Real) := by
  intro z hz
  constructor
  · intro i
    simpa only [Pi.zero_apply] using hz.1 i
  · intro i
    change z i <= 1
    exact (Finset.single_le_sum (fun k _hk => hz.1 k)
      (Finset.mem_univ i)).trans hz.2

theorem isCompact_fourFiveClosedSimplex (m : Nat) :
    IsCompact (fourFiveClosedSimplex m) :=
  isCompact_Icc.of_isClosed_subset
    (isClosed_fourFiveClosedSimplex m)
    (fourFiveClosedSimplex_subset_Icc m)















theorem fourFiveSimplexDenominator_pos
    {m : Nat} {T : Real} {z : Fin m -> Real}
    (hT : 0 <= T) (hz : z ∈ fourFiveClosedSimplex m) :
    0 < fourFiveSimplexDenominator m T z := by
  have hfactor : ∀ i : Fin m, 0 < 1 + T * z i := by
    intro i
    have hmul : 0 <= T * z i := mul_nonneg hT (hz.1 i)
    linarith
  have hprod : 0 < fourFiveSimplexFactorProduct m T z := by
    unfold fourFiveSimplexFactorProduct
    exact Finset.prod_pos fun i _hi => hfactor i
  have hslack : 0 <= 1 - ∑ i, z i := sub_nonneg.mpr hz.2
  have hrem : 0 < fourFiveSimplexRemainderFactor m T z := by
    unfold fourFiveSimplexRemainderFactor
    have := mul_nonneg hT hslack
    linarith
  exact mul_pos hprod hrem

private theorem continuous_fourFiveSimplexDenominator (m : Nat) :
    Continuous (fun p : Real × (Fin m -> Real) =>
      fourFiveSimplexDenominator m p.1 p.2) := by
  unfold fourFiveSimplexDenominator fourFiveSimplexFactorProduct
    fourFiveSimplexRemainderFactor
  fun_prop

private theorem continuous_fourFiveSimplexDenominatorDerivative (m : Nat) :
    Continuous (fun p : Real × (Fin m -> Real) =>
      fourFiveSimplexDenominatorDerivative m p.1 p.2) := by
  unfold fourFiveSimplexDenominatorDerivative
    fourFiveSimplexFactorProductDerivative
    fourFiveSimplexFactorProduct fourFiveSimplexRemainderFactor
  fun_prop

theorem continuousOn_fourFiveFixedSimplexIntegrand (m : Nat) :
    ContinuousOn
      (fun p : Real × (Fin m -> Real) =>
        fourFiveFixedSimplexIntegrand m p.1 p.2)
      (Set.Icc (0 : Real) 3 ×ˢ fourFiveClosedSimplex m) := by
  intro p hp
  have hden : 0 < fourFiveSimplexDenominator m p.1 p.2 :=
    fourFiveSimplexDenominator_pos hp.1.1 hp.2
  apply ContinuousAt.continuousWithinAt
  unfold fourFiveFixedSimplexIntegrand
  exact (continuousAt_fst.pow m).div
    (continuous_fourFiveSimplexDenominator m).continuousAt hden.ne'

theorem continuousOn_fourFiveFixedSimplexIntegrandDerivative (m : Nat) :
    ContinuousOn
      (fun p : Real × (Fin m -> Real) =>
        fourFiveFixedSimplexIntegrandDerivative m p.1 p.2)
      (Set.Icc (0 : Real) 3 ×ˢ fourFiveClosedSimplex m) := by
  intro p hp
  have hden : 0 < fourFiveSimplexDenominator m p.1 p.2 :=
    fourFiveSimplexDenominator_pos hp.1.1 hp.2
  apply ContinuousAt.continuousWithinAt
  unfold fourFiveFixedSimplexIntegrandDerivative
  have hnum : ContinuousAt
      (fun q : Real × (Fin m -> Real) =>
        (((m : Real) * q.1 ^ (m - 1)) *
              fourFiveSimplexDenominator m q.1 q.2 -
            q.1 ^ m *
              fourFiveSimplexDenominatorDerivative m q.1 q.2)) p := by
    exact ((continuousAt_const.mul (continuousAt_fst.pow (m - 1))).mul
      (continuous_fourFiveSimplexDenominator m).continuousAt).sub
        ((continuousAt_fst.pow m).mul
          (continuous_fourFiveSimplexDenominatorDerivative m).continuousAt)
  exact hnum.div
    ((continuous_fourFiveSimplexDenominator m).continuousAt.pow 2)
    (pow_ne_zero 2 hden.ne')

private theorem hasDerivAt_fourFiveSimplexFactorProduct
    (m : Nat) (T : Real) (z : Fin m -> Real) :
    HasDerivAt (fun t => fourFiveSimplexFactorProduct m t z)
      (fourFiveSimplexFactorProductDerivative m T z) T := by
  have hfactor : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : Real => 1 + t * z i) (z i) T := by
    intro i _hi
    convert (hasDerivAt_const T (1 : Real)).add
      ((hasDerivAt_id T).mul_const (z i)) using 1
    ring
  simpa [fourFiveSimplexFactorProduct,
    fourFiveSimplexFactorProductDerivative, smul_eq_mul] using
      (HasDerivAt.fun_finset_prod hfactor)

private theorem hasDerivAt_fourFiveSimplexRemainderFactor
    (m : Nat) (T : Real) (z : Fin m -> Real) :
    HasDerivAt (fun t => fourFiveSimplexRemainderFactor m t z)
      (1 - ∑ i, z i) T := by
  convert (hasDerivAt_const T (1 : Real)).add
    ((hasDerivAt_id T).mul_const (1 - ∑ i, z i)) using 1
  ring

private theorem hasDerivAt_fourFiveSimplexDenominator
    (m : Nat) (T : Real) (z : Fin m -> Real) :
    HasDerivAt (fun t => fourFiveSimplexDenominator m t z)
      (fourFiveSimplexDenominatorDerivative m T z) T := by
  have hp := hasDerivAt_fourFiveSimplexFactorProduct m T z
  have hr := hasDerivAt_fourFiveSimplexRemainderFactor m T z
  simpa [fourFiveSimplexDenominator,
    fourFiveSimplexDenominatorDerivative] using hp.mul hr

theorem hasDerivAt_fourFiveFixedSimplexIntegrand
    {m : Nat} {T : Real} {z : Fin m -> Real}
    (hT : 0 <= T) (hz : z ∈ fourFiveClosedSimplex m) :
    HasDerivAt (fun t => fourFiveFixedSimplexIntegrand m t z)
      (fourFiveFixedSimplexIntegrandDerivative m T z) T := by
  have hpow : HasDerivAt (fun t : Real => t ^ m)
      ((m : Real) * T ^ (m - 1)) T :=
    hasDerivAt_pow m T
  have hden := hasDerivAt_fourFiveSimplexDenominator m T z
  have hdenne : fourFiveSimplexDenominator m T z ≠ 0 :=
    (fourFiveSimplexDenominator_pos hT hz).ne'
  simpa [fourFiveFixedSimplexIntegrand,
    fourFiveFixedSimplexIntegrandDerivative] using
      hpow.div hden hdenne

/-! ## Differentiation under the compact-simplex integral -/





private theorem integrable_fourFiveFixedSimplexIntegrand
    {m : Nat} {T : Real} (hT : T ∈ Set.Icc (0 : Real) 3) :
    Integrable (fourFiveFixedSimplexIntegrand m T)
      (volume.restrict (fourFiveClosedSimplex m)) := by
  change IntegrableOn (fourFiveFixedSimplexIntegrand m T)
    (fourFiveClosedSimplex m) volume
  apply ContinuousOn.integrableOn_compact
    (isCompact_fourFiveClosedSimplex m)
  exact (continuousOn_fourFiveFixedSimplexIntegrand m).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨hT, hz⟩)

private theorem integrable_fourFiveFixedSimplexIntegrandDerivative
    {m : Nat} {T : Real} (hT : T ∈ Set.Icc (0 : Real) 3) :
    Integrable (fourFiveFixedSimplexIntegrandDerivative m T)
      (volume.restrict (fourFiveClosedSimplex m)) := by
  change IntegrableOn (fourFiveFixedSimplexIntegrandDerivative m T)
    (fourFiveClosedSimplex m) volume
  apply ContinuousOn.integrableOn_compact
    (isCompact_fourFiveClosedSimplex m)
  exact (continuousOn_fourFiveFixedSimplexIntegrandDerivative m).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz => ⟨hT, hz⟩)

theorem hasDerivAt_fourFiveFixedSimplexKernel
    {m : Nat} {T : Real} (hT : T ∈ Set.Ioo (0 : Real) 3) :
    HasDerivAt (fourFiveFixedSimplexKernel m)
      (fourFiveFixedSimplexKernelDerivative m T) T := by
  let P : Set (Real × (Fin m -> Real)) :=
    Set.Icc (0 : Real) 3 ×ˢ fourFiveClosedSimplex m
  have hPcompact : IsCompact P :=
    isCompact_Icc.prod (isCompact_fourFiveClosedSimplex m)
  obtain ⟨C, hC⟩ := hPcompact.exists_bound_of_continuousOn
    (continuousOn_fourFiveFixedSimplexIntegrandDerivative m)
  have hsimplexMeas : MeasurableSet (fourFiveClosedSimplex m) :=
    (isClosed_fourFiveClosedSimplex m).measurableSet
  have hnhds : Set.Ioo (0 : Real) 3 ∈ nhds T :=
    Ioo_mem_nhds hT.1 hT.2
  have hresult := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (fourFiveClosedSimplex m))
    (F := fourFiveFixedSimplexIntegrand m)
    (x₀ := T)
    (bound := fun _ : Fin m -> Real => C)
    (s := Set.Ioo (0 : Real) 3) hnhds
    (by
      filter_upwards [hnhds] with t ht
      exact (integrable_fourFiveFixedSimplexIntegrand
        ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable)
    (integrable_fourFiveFixedSimplexIntegrand
      ⟨hT.1.le, hT.2.le⟩)
    (F' := fourFiveFixedSimplexIntegrandDerivative m)
    (integrable_fourFiveFixedSimplexIntegrandDerivative
      ⟨hT.1.le, hT.2.le⟩).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hsimplexMeas] with z hz
      intro t ht
      exact hC (t, z) ⟨⟨ht.1.le, ht.2.le⟩, hz⟩)
    (by
      change IntegrableOn (fun _ : Fin m -> Real => C)
        (fourFiveClosedSimplex m) volume
      exact integrableOn_const
        (isCompact_fourFiveClosedSimplex m).measure_ne_top)
    (by
      filter_upwards [ae_restrict_mem hsimplexMeas] with z hz
      intro t ht
      exact hasDerivAt_fourFiveFixedSimplexIntegrand ht.1.le hz)
  simpa [fourFiveFixedSimplexKernel,
    fourFiveFixedSimplexKernelDerivative] using hresult.2

theorem continuousOn_fourFiveFixedSimplexKernelDerivative (m : Nat) :
    ContinuousOn (fourFiveFixedSimplexKernelDerivative m)
      (Set.Icc (0 : Real) 3) := by
  let P : Set (Real × (Fin m -> Real)) :=
    Set.Icc (0 : Real) 3 ×ˢ fourFiveClosedSimplex m
  have hPcompact : IsCompact P :=
    isCompact_Icc.prod (isCompact_fourFiveClosedSimplex m)
  obtain ⟨C, hC⟩ := hPcompact.exists_bound_of_continuousOn
    (continuousOn_fourFiveFixedSimplexIntegrandDerivative m)
  have hsimplexMeas : MeasurableSet (fourFiveClosedSimplex m) :=
    (isClosed_fourFiveClosedSimplex m).measurableSet
  unfold fourFiveFixedSimplexKernelDerivative
  apply continuousOn_of_dominated
    (μ := volume.restrict (fourFiveClosedSimplex m))
    (bound := fun _ : Fin m -> Real => C)
  · intro t ht
    exact (integrable_fourFiveFixedSimplexIntegrandDerivative ht).aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem hsimplexMeas] with z hz
    exact hC (t, z) ⟨ht, hz⟩
  · change IntegrableOn (fun _ : Fin m -> Real => C)
      (fourFiveClosedSimplex m) volume
    exact integrableOn_const
      (isCompact_fourFiveClosedSimplex m).measure_ne_top
  · filter_upwards [ae_restrict_mem hsimplexMeas] with z hz
    exact (continuousOn_fourFiveFixedSimplexIntegrandDerivative m).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, hz⟩)



/-! ## The four ordered continuum kernels -/

















theorem hasDerivAt_fourFiveContinuumKernelOne
    {u : Real} (hu : u ≠ 0) :
    HasDerivAt fourFiveContinuumKernelOne
      (fourFiveContinuumKernelOneDerivative u) u := by
  simpa [fourFiveContinuumKernelOne,
    fourFiveContinuumKernelOneDerivative] using hasDerivAt_inv hu

theorem hasDerivAt_fourFiveContinuumKernelTwo
    {u : Real} (hu : u ∈ Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) :
    HasDerivAt fourFiveContinuumKernelTwo
      (fourFiveContinuumKernelTwoDerivative u) u := by
  have hT : u - 2 ∈ Set.Ioo (0 : Real) 3 := by
    constructor <;> linarith [hu.1, hu.2]
  have h := hasDerivAt_fourFiveFixedSimplexKernel (m := 1) hT
  convert h.comp u ((hasDerivAt_id u).sub_const 2) using 1;
    simp [fourFiveContinuumKernelTwoDerivative]

theorem hasDerivAt_fourFiveContinuumKernelThree
    {u : Real} (hu : u ∈ Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) :
    HasDerivAt fourFiveContinuumKernelThree
      (fourFiveContinuumKernelThreeDerivative u) u := by
  have hT : u - 3 ∈ Set.Ioo (0 : Real) 3 := by
    constructor <;> linarith [hu.1, hu.2]
  have h := hasDerivAt_fourFiveFixedSimplexKernel (m := 2) hT
  convert h.comp u ((hasDerivAt_id u).sub_const 3) using 1;
    simp [fourFiveContinuumKernelThreeDerivative]

theorem hasDerivAt_fourFiveContinuumKernelFour
    {u : Real} (hu : u ∈ Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) :
    HasDerivAt fourFiveContinuumKernelFour
      (fourFiveContinuumKernelFourDerivative u) u := by
  have hT : u - 4 ∈ Set.Ioo (0 : Real) 3 := by
    constructor <;> linarith [hu.1, hu.2]
  have h := hasDerivAt_fourFiveFixedSimplexKernel (m := 3) hT
  convert h.comp u ((hasDerivAt_id u).sub_const 4) using 1;
    simp [fourFiveContinuumKernelFourDerivative]

private theorem continuousOn_fourFiveContinuumKernelTwoDerivative :
    ContinuousOn fourFiveContinuumKernelTwoDerivative
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
  unfold fourFiveContinuumKernelTwoDerivative
  exact (continuousOn_fourFiveFixedSimplexKernelDerivative 1).comp
    (continuous_id.sub continuous_const).continuousOn
    (by intro u hu; constructor <;> linarith [hu.1, hu.2])

private theorem continuousOn_fourFiveContinuumKernelThreeDerivative :
    ContinuousOn fourFiveContinuumKernelThreeDerivative
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
  unfold fourFiveContinuumKernelThreeDerivative
  exact (continuousOn_fourFiveFixedSimplexKernelDerivative 2).comp
    (continuous_id.sub continuous_const).continuousOn
    (by intro u hu; constructor <;> linarith [hu.1, hu.2])

private theorem continuousOn_fourFiveContinuumKernelFourDerivative :
    ContinuousOn fourFiveContinuumKernelFourDerivative
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
  unfold fourFiveContinuumKernelFourDerivative
  exact (continuousOn_fourFiveFixedSimplexKernelDerivative 3).comp
    (continuous_id.sub continuous_const).continuousOn
    (by intro u hu; constructor <;> linarith [hu.1, hu.2])





theorem hasDerivAt_fourFiveContinuumMixtureKernel
    {u : Real} (hu : u ∈ Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) :
    HasDerivAt fourFiveContinuumMixtureKernel
      (fourFiveContinuumMixtureKernelDerivative u) u := by
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have h1 := hasDerivAt_fourFiveContinuumKernelOne hu0
  have h2 := (hasDerivAt_fourFiveContinuumKernelTwo hu).div_const 2
  have h3 := (hasDerivAt_fourFiveContinuumKernelThree hu).div_const 6
  have h4 := (hasDerivAt_fourFiveContinuumKernelFour hu).div_const 24
  simpa [fourFiveContinuumMixtureKernel,
    fourFiveContinuumMixtureKernelDerivative] using
      ((h1.add h2).add h3).add h4

theorem continuousOn_fourFiveContinuumMixtureKernel :
    ContinuousOn fourFiveContinuumMixtureKernel
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
  intro u hu
  exact (hasDerivAt_fourFiveContinuumMixtureKernel hu).continuousAt.continuousWithinAt

theorem continuousOn_fourFiveContinuumMixtureKernelDerivative :
    ContinuousOn fourFiveContinuumMixtureKernelDerivative
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
  unfold fourFiveContinuumMixtureKernelDerivative
  have h1 : ContinuousOn fourFiveContinuumKernelOneDerivative
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
    intro u hu
    unfold fourFiveContinuumKernelOneDerivative
    have hu0 : u ≠ 0 := by linarith [hu.1]
    exact (((continuousAt_id.pow 2).inv₀
      (pow_ne_zero 2 hu0)).neg).continuousWithinAt
  exact (((h1.add
      (continuousOn_fourFiveContinuumKernelTwoDerivative.div_const 2)).add
      (continuousOn_fourFiveContinuumKernelThreeDerivative.div_const 6)).add
      (continuousOn_fourFiveContinuumKernelFourDerivative.div_const 24))

/-- One compact constant bounds the paper's mixture kernel and its first
derivative on the padded four/five range. -/
theorem exists_fourFiveContinuumMixtureKernel_uniform_C1_bound :
    ∃ C : Real, 0 < C ∧
      ∀ u ∈ Set.Icc ((41 : Real) / 10) ((47 : Real) / 10),
        |fourFiveContinuumMixtureKernel u| <= C ∧
        |fourFiveContinuumMixtureKernelDerivative u| <= C := by
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    continuousOn_fourFiveContinuumMixtureKernel
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    continuousOn_fourFiveContinuumMixtureKernelDerivative
  have hu : ((41 : Real) / 10) ∈
      Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by norm_num
  have hC0nonneg : 0 <= C0 :=
    (norm_nonneg (fourFiveContinuumMixtureKernel ((41 : Real) / 10))).trans
      (hC0 _ hu)
  have hC1nonneg : 0 <= C1 :=
    (norm_nonneg
      (fourFiveContinuumMixtureKernelDerivative ((41 : Real) / 10))).trans
      (hC1 _ hu)
  refine ⟨1 + C0 + C1, by linarith, ?_⟩
  intro u hu
  constructor
  · have h := hC0 u hu
    rw [Real.norm_eq_abs] at h
    linarith
  · have h := hC1 u hu
    rw [Real.norm_eq_abs] at h
    linarith

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveCellLebesgueIdentification -/
section


/-!
# Log-log cells as literal Lebesgue cells

The continuum atom used by the reciprocal-prime BV transfer is not a
formal surrogate: on every integer cell `(m-1,m]` it is exactly the
Lebesgue integral of `dx / (x log x)`.  This file proves that identity and
rewrites the one-, two-, and three-coordinate cell products as products of
literal Lebesgue cell integrals.

The endpoint convention is immaterial for these absolutely continuous
cell measures.  No limiting argument is used in this identification.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory



theorem hasDerivAt_fourFiveLogLogPrimitiveReal
    {x : Real} (hx : 1 < x) :
    HasDerivAt (fun t : Real => Real.log (Real.log t))
      (fourFiveLogLogLebesgueDensity x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have hlog0 : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hd := (Real.hasDerivAt_log hx0).log hlog0
  convert hd using 1
  unfold fourFiveLogLogLebesgueDensity
  field_simp [hx0, hlog0]

theorem continuousOn_fourFiveLogLogLebesgueDensity
    {a b : Real} (ha : 1 < a) :
    ContinuousOn fourFiveLogLogLebesgueDensity (Set.Icc a b) := by
  intro x hx
  have hx1 : 1 < x := ha.trans_le hx.1
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
  have hlog0 : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
  unfold fourFiveLogLogLebesgueDensity
  exact ContinuousAt.continuousWithinAt
    (continuousAt_const.div
      (continuousAt_id.mul (Real.continuousAt_log hx0))
      (mul_ne_zero hx0 hlog0))

/-- Exact fundamental-theorem identity on an arbitrary interval above one. -/
theorem integral_fourFiveLogLogLebesgueDensity
    {a b : Real} (ha : 1 < a) (hab : a <= b) :
    (∫ x in a..b, fourFiveLogLogLebesgueDensity x) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hab] at hx
    exact hasDerivAt_fourFiveLogLogPrimitiveReal (ha.trans_le hx.1)
  · exact (continuousOn_fourFiveLogLogLebesgueDensity ha)
      |>.intervalIntegrable_of_Icc hab



/-- Every log-log difference cell beyond `2` is its exact Lebesgue cell
integral. -/
theorem fourFiveLogLogCell_eq_lebesgueCell
    {m : Nat} (hm : 3 <= m) :
    fourFiveLogLogPrimitive m - fourFiveLogLogPrimitive (m - 1) =
      fourFiveLogLogLebesgueCellAtom m := by
  have hleft : (1 : Real) < ((m - 1 : Nat) : Real) := by
    exact_mod_cast (show 1 < m - 1 by omega)
  have horder : ((m - 1 : Nat) : Real) <= (m : Real) := by
    exact_mod_cast Nat.sub_le m 1
  rw [fourFiveLogLogLebesgueCellAtom,
    integral_fourFiveLogLogLebesgueDensity hleft horder]
  rfl

/-- Anchored continuum atoms are the same literal cell integrals on their
support. -/
theorem fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell
    {A m : Nat} (hA : 2 <= A) :
    fourFiveAnchoredLogLogCellAtom A m =
      if A < m then fourFiveLogLogLebesgueCellAtom m else 0 := by
  unfold fourFiveAnchoredLogLogCellAtom
  by_cases hAm : A < m
  · rw [if_pos hAm, if_pos hAm]
    exact fourFiveLogLogCell_eq_lebesgueCell (by omega)
  · rw [if_neg hAm, if_neg hAm]









/-- Exact one-coordinate cell-to-Lebesgue identification. -/
theorem fourFiveContinuumLogLogProductOne_eq_lebesgueCells
    (K : Nat -> Real) {A Y : Nat} (hA : 2 <= A) :
    fourFiveContinuumLogLogProductOne K A Y =
      fourFiveLebesgueCellProductOne K A Y := by
  unfold fourFiveContinuumLogLogProductOne
    fourFiveLebesgueCellProductOne fourFiveFiniteProductOne
  apply Finset.sum_congr rfl
  intro m hm
  have hAm := (Finset.mem_Ioc.mp hm).1
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hA, if_pos hAm]

/-- Exact two-coordinate cell-to-Lebesgue identification. -/
theorem fourFiveContinuumLogLogProductTwo_eq_lebesgueCells
    (K : Nat -> Nat -> Real) {A Y : Nat} (hA : 2 <= A) :
    fourFiveContinuumLogLogProductTwo K A Y =
      fourFiveLebesgueCellProductTwo K A Y := by
  unfold fourFiveContinuumLogLogProductTwo
    fourFiveLebesgueCellProductTwo fourFiveFiniteProductTwo
  apply Finset.sum_congr rfl
  intro i hi
  have hAi := (Finset.mem_Ioc.mp hi).1
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hA, if_pos hAi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hAj := (Finset.mem_Ioc.mp hj).1
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hA, if_pos hAj]

/-- Exact three-coordinate cell-to-Lebesgue identification. -/
theorem fourFiveContinuumLogLogProductThree_eq_lebesgueCells
    (K : Nat -> Nat -> Nat -> Real) {A Y : Nat} (hA : 2 <= A) :
    fourFiveContinuumLogLogProductThree K A Y =
      fourFiveLebesgueCellProductThree K A Y := by
  unfold fourFiveContinuumLogLogProductThree
    fourFiveLebesgueCellProductThree fourFiveFiniteProductThree
  apply Finset.sum_congr rfl
  intro i hi
  have hAi := (Finset.mem_Ioc.mp hi).1
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hA, if_pos hAi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hAj := (Finset.mem_Ioc.mp hj).1
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hA, if_pos hAj]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hAk := (Finset.mem_Ioc.mp hk).1
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hA, if_pos hAk]

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveOrderedMixtureAssembly -/
section


/-!
# Final factorial assembly for the ordered four/five mixture

This file is the algebraic terminus of the ordered-prime calculation.  It
defines the four fixed-simplex continuum layer mains, records the exact
`1, 1/2!, 1/3!, 1/4!` error ledger, and turns four layerwise estimates into
the repository's `FourFiveOrderedPrimeMixtureEstimate` proposition.

The second assembly theorem plugs in the exact last-prime endpoint estimates
from `BankPaperFourFiveOrderedLastPrimeExpansion`.  Its only remaining input
is the displayed four-layer bridge from the last-prime logarithmic integrals
to the fixed-simplex continuum layers.  The bridge budget exposes separately
the already-proved moving-face telescope losses

`0, 2 E, 4 E M, 6 E M^2`

and user-supplied cell-quadrature losses.  Thus the still-missing analytic
step is explicit in the theorem statement rather than hidden in a new axiom.
-/

open scoped BigOperators

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

/-! ## The four fixed-simplex layer main terms -/















/-- In the actual four/five chamber, the standard positive-endpoint
assumptions and the padded logarithmic-coordinate range discharge all four
interval-integrability hypotheses in the finite-linearity theorem above. -/
theorem
    fourFiveContinuumOrderedMixtureMain_eq_mixtureIntegralMain_of_paperRange
    {y A B : Nat}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hrange : ∀ t ∈ Set.Icc (A : Real) (B : Real),
      Real.log t / Real.log (y : Real) ∈
        Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) :
    fourFiveContinuumOrderedMixtureMain y A B =
      fourFiveContinuumMixtureIntegralMain y A B := by
  have hAB' : (A : Real) <= (B : Real) := by
    exact_mod_cast hAB
  have hypos : (0 : Real) < (y : Real) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hy)
  have hyA' : (y : Real) <= (A : Real) := by
    exact_mod_cast hyA
  have hcoord : ContinuousOn
      (fun t : Real => Real.log t / Real.log (y : Real))
      (Set.Icc (A : Real) (B : Real)) := by
    intro t ht
    have ht0 : t ≠ 0 :=
      ne_of_gt (hypos.trans_le (hyA'.trans ht.1))
    exact ((Real.continuousAt_log ht0).div_const
      (Real.log (y : Real))).continuousWithinAt
  have hk1 : ContinuousOn fourFiveContinuumKernelOne
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
    intro u hu
    exact (hasDerivAt_fourFiveContinuumKernelOne
      (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hk2 : ContinuousOn fourFiveContinuumKernelTwo
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
    intro u hu
    exact (hasDerivAt_fourFiveContinuumKernelTwo
      hu).continuousAt.continuousWithinAt
  have hk3 : ContinuousOn fourFiveContinuumKernelThree
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
    intro u hu
    exact (hasDerivAt_fourFiveContinuumKernelThree
      hu).continuousAt.continuousWithinAt
  have hk4 : ContinuousOn fourFiveContinuumKernelFour
      (Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) := by
    intro u hu
    exact (hasDerivAt_fourFiveContinuumKernelFour
      hu).continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable
      (fun t : Real => fourFiveContinuumKernelOne
        (Real.log t / Real.log (y : Real)))
      MeasureTheory.volume (A : Real) (B : Real) :=
    (hk1.comp' hcoord hrange).intervalIntegrable_of_Icc hAB'
  have h2 : IntervalIntegrable
      (fun t : Real => fourFiveContinuumKernelTwo
        (Real.log t / Real.log (y : Real)))
      MeasureTheory.volume (A : Real) (B : Real) :=
    (hk2.comp' hcoord hrange).intervalIntegrable_of_Icc hAB'
  have h3 : IntervalIntegrable
      (fun t : Real => fourFiveContinuumKernelThree
        (Real.log t / Real.log (y : Real)))
      MeasureTheory.volume (A : Real) (B : Real) :=
    (hk3.comp' hcoord hrange).intervalIntegrable_of_Icc hAB'
  have h4 : IntervalIntegrable
      (fun t : Real => fourFiveContinuumKernelFour
        (Real.log t / Real.log (y : Real)))
      MeasureTheory.volume (A : Real) (B : Real) :=
    (hk4.comp' hcoord hrange).intervalIntegrable_of_Icc hAB'
  exact
    fourFiveContinuumOrderedMixtureMain_eq_mixtureIntegralMain_of_intervalIntegrable
      h1 h2 h3 h4



/-- The finite definition of the ordered mixture enumerated layer by layer. -/
theorem fourFiveOrderedPrimeMixture_eq_explicitLayers
    (y A B : Nat) :
    fourFiveOrderedPrimeMixture y A B =
      (fourFiveOrderedPrimeLayerMass 1 y A B : Real) +
      (fourFiveOrderedPrimeLayerMass 2 y A B : Real) / 2 +
      (fourFiveOrderedPrimeLayerMass 3 y A B : Real) / 6 +
      (fourFiveOrderedPrimeLayerMass 4 y A B : Real) / 24 := by
  norm_num [fourFiveOrderedPrimeMixture, Finset.sum_Icc_succ_top]

/-! ## Pure factorial error assembly -/

/-- Four layerwise estimates imply the final ordered-mixture estimate with
the exact factorial ledger. -/
theorem fourFiveOrderedPrimeMixtureEstimate_of_layerBounds
    {y A B : Nat} {L1 L2 L3 L4 e1 e2 e3 e4 : Real}
    (h1 : abs ((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) <= e1)
    (h2 : abs ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) <= e2)
    (h3 : abs ((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) <= e3)
    (h4 : abs ((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) <= e4) :
    FourFiveOrderedPrimeMixtureEstimate y A B
      (L1 + L2 / 2 + L3 / 6 + L4 / 24)
      (fourFiveFactorialErrorLedger e1 e2 e3 e4) := by
  unfold FourFiveOrderedPrimeMixtureEstimate
  rw [fourFiveOrderedPrimeMixture_eq_explicitLayers]
  unfold fourFiveFactorialErrorLedger
  have h2' :
      abs (((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2) <=
        e2 / 2 := by
    rw [abs_div]
    norm_num
    exact div_le_div_of_nonneg_right h2 (by norm_num)
  have h3' :
      abs (((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6) <=
        e3 / 6 := by
    rw [abs_div]
    norm_num
    exact div_le_div_of_nonneg_right h3 (by norm_num)
  have h4' :
      abs (((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) <=
        e4 / 24 := by
    rw [abs_div]
    norm_num
    exact div_le_div_of_nonneg_right h4 (by norm_num)
  have hrewrite :
      (fourFiveOrderedPrimeLayerMass 1 y A B : Real) +
          (fourFiveOrderedPrimeLayerMass 2 y A B : Real) / 2 +
          (fourFiveOrderedPrimeLayerMass 3 y A B : Real) / 6 +
          (fourFiveOrderedPrimeLayerMass 4 y A B : Real) / 24 -
        (L1 + L2 / 2 + L3 / 6 + L4 / 24) =
      ((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
        ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2 +
        ((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6 +
        ((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24 := by
    ring
  rw [hrewrite]
  calc
    abs (((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
          ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2 +
          ((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6 +
          ((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) <=
        abs ((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
          abs (((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2) +
          abs (((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6) +
          abs (((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) := by
      calc
        abs (((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
            ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2 +
            ((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6 +
            ((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) <=
          abs (((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
            ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2 +
            ((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6) +
          abs (((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) :=
            abs_add_le _ _
        _ <= (abs (((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
              ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2) +
            abs (((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6)) +
          abs (((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) :=
            by
              have htriangle := abs_add_le
                (((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
                  ((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2)
                (((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6)
              linarith
        _ <= (abs ((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1) +
              abs (((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2) +
            abs (((fourFiveOrderedPrimeLayerMass 3 y A B : Real) - L3) / 6)) +
          abs (((fourFiveOrderedPrimeLayerMass 4 y A B : Real) - L4) / 24) :=
            by
              have htriangle := abs_add_le
                ((fourFiveOrderedPrimeLayerMass 1 y A B : Real) - L1)
                (((fourFiveOrderedPrimeLayerMass 2 y A B : Real) - L2) / 2)
              linarith
    _ <= e1 + e2 / 2 + e3 / 6 + e4 / 24 := by
      exact add_le_add (add_le_add (add_le_add h1 h2') h3') h4'

/-! ## The exact remaining bridge contract -/











end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveRealLastPrimeEndpoint -/
section


/-!
# Real moving endpoints for the exposed last prime

The natural quotient endpoints used for the first exact cardinal expansion
are convenient combinatorially, but they introduce an avoidable unit-cell
rounding loss before the physical substitution `t = qv`.  The prime-counting
endpoint theorem accepts arbitrary real endpoints.  We therefore apply it at

`a = max y (A/q)` and `b = B/q`

in the real field.  Their natural floors are exactly the earlier quotient
endpoints, so the prime fibre is unchanged.  After this refinement the
physical substitution has the exact endpoints `max (q*y) A` and `B`.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization



theorem fourFiveRealPrefixProduct_pos
    {m y B : Nat} {q : Fin m -> Nat}
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B) :
    0 < fourFiveRealPrefixProduct q := by
  unfold fourFiveRealPrefixProduct
  exact_mod_cast fourFiveOrderedPrimePrefix_prod_pos hq





theorem floor_fourFiveLastPrimeRealUpper
    {m : Nat} (q : Fin m -> Nat) (B : Nat) :
    ⌊fourFiveLastPrimeRealUpper q B⌋₊ =
      fourFiveLastPrimeUpper q B := by
  unfold fourFiveLastPrimeRealUpper fourFiveRealPrefixProduct
    fourFiveLastPrimeUpper
  exact Nat.floor_div_eq_div B (∏ i, q i)

theorem floor_fourFiveLastPrimeRealLower
    {m : Nat} (q : Fin m -> Nat) (y A : Nat) :
    ⌊fourFiveLastPrimeRealLower q y A⌋₊ =
      fourFiveLastPrimeLower q y A := by
  unfold fourFiveLastPrimeRealLower fourFiveRealPrefixProduct
    fourFiveLastPrimeLower
  by_cases hright : (y : Real) <=
      (A : Real) / ((∏ i, q i : Nat) : Real)
  · have hrightNat : y <= A / ∏ i, q i := by
      rw [← Nat.floor_div_eq_div (K := Real)]
      exact Nat.le_floor hright
    rw [max_eq_right hright, Nat.floor_div_eq_div,
      max_eq_right hrightNat]
  · have hleft : (A : Real) / ((∏ i, q i : Nat) : Real) <=
        (y : Real) := le_of_not_ge hright
    have hleftNat : A / ∏ i, q i <= y := by
      rw [← Nat.floor_div_eq_div (K := Real)]
      exact Nat.floor_le_of_le hleft
    rw [max_eq_left hleft, Nat.floor_natCast,
      max_eq_left hleftNat]







theorem fourFiveLastPrimeRealLower_ge_y
    {m y A : Nat} (q : Fin m -> Nat) :
    (y : Real) <= fourFiveLastPrimeRealLower q y A := by
  exact le_max_left _ _





/-- Exact linear change of variables at the real moving endpoints. -/
theorem fourFiveLastPrimeRealIntegral_eq_physicalIntegral
    {m y A B : Nat} {q : Fin m -> Nat}
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B) :
    fourFiveLastPrimeRealIntegral q y A B =
      fourFiveLastPrimeRealPhysicalIntegral q y A B := by
  have hQne : fourFiveRealPrefixProduct q ≠ 0 :=
    (fourFiveRealPrefixProduct_pos hq).ne'
  by_cases hLU : fourFiveLastPrimeRealLower q y A <=
      fourFiveLastPrimeRealUpper q B
  · simp only [fourFiveLastPrimeRealIntegral,
      fourFiveLastPrimeRealPhysicalIntegral, hLU, if_true]
    have hsubst := intervalIntegral.integral_comp_mul_left
      (fun t : Real =>
        1 / Real.log (t / fourFiveRealPrefixProduct q)) hQne
      (a := fourFiveLastPrimeRealLower q y A)
      (b := fourFiveLastPrimeRealUpper q B)
    calc
      (∫ v in fourFiveLastPrimeRealLower q y A..
          fourFiveLastPrimeRealUpper q B, 1 / Real.log v) =
          ∫ v in fourFiveLastPrimeRealLower q y A..
            fourFiveLastPrimeRealUpper q B,
            1 / Real.log
              (fourFiveRealPrefixProduct q * v /
                fourFiveRealPrefixProduct q) := by
        apply intervalIntegral.integral_congr
        intro v _hv
        change 1 / Real.log v =
          1 / Real.log
            (fourFiveRealPrefixProduct q * v /
              fourFiveRealPrefixProduct q)
        rw [mul_div_cancel_left₀ v hQne]
      _ = (fourFiveRealPrefixProduct q)⁻¹ *
          ∫ t in
              fourFiveRealPrefixProduct q *
                  fourFiveLastPrimeRealLower q y A..
              fourFiveRealPrefixProduct q *
                  fourFiveLastPrimeRealUpper q B,
            1 / Real.log (t / fourFiveRealPrefixProduct q) := by
        simpa only [smul_eq_mul] using hsubst
  · simp [fourFiveLastPrimeRealIntegral,
      fourFiveLastPrimeRealPhysicalIntegral, hLU]







theorem fourFiveOrderedLastPrimeRealIntegralLayer_eq_physicalLayer
    (m y A B : Nat) :
    fourFiveOrderedLastPrimeRealIntegralLayer m y A B =
      fourFiveOrderedLastPrimeRealPhysicalLayer m y A B := by
  unfold fourFiveOrderedLastPrimeRealIntegralLayer
    fourFiveOrderedLastPrimeRealPhysicalLayer
  apply Finset.sum_congr rfl
  intro q hq
  exact fourFiveLastPrimeRealIntegral_eq_physicalIntegral hq

/-- The same exact prime fibre, estimated directly at its real endpoints. -/
theorem abs_fourFiveLastPrimeFiber_card_sub_realIntegral_le
    {m y A B : Nat} {q : Fin m -> Nat} {C X0 : Real}
    (_hC : 0 < C) (_hX0 : 3 <= X0) (hy : X0 <= (y : Real))
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B)
    (hPNT : ∀ a b : Real, X0 <= a → a <= b →
      abs (((Nat.primeCounting ⌊b⌋₊ : Real) -
          (Nat.primeCounting ⌊a⌋₊ : Real)) -
          (∫ v in a..b, 1 / Real.log v)) <=
        3 * C * b / Real.log a ^ 5) :
    abs (((fourFiveLastPrimeFiber q y A B).card : Real) -
        fourFiveLastPrimeRealIntegral q y A B) <=
      fourFiveLastPrimeRealEndpointError C q y A B := by
  by_cases hLU : fourFiveLastPrimeRealLower q y A <=
      fourFiveLastPrimeRealUpper q B
  · have hnatLU : fourFiveLastPrimeLower q y A <=
        fourFiveLastPrimeUpper q B := by
      rw [← floor_fourFiveLastPrimeRealLower,
        ← floor_fourFiveLastPrimeRealUpper]
      exact Nat.floor_mono hLU
    have hcountNat :=
      fourFiveLastPrimeFiber_card_eq_primeCounting_sub hq hnatLU
    have hpiMono :
        Nat.primeCounting (fourFiveLastPrimeLower q y A) <=
          Nat.primeCounting (fourFiveLastPrimeUpper q B) :=
      Nat.monotone_primeCounting hnatLU
    have hcountReal :
        ((fourFiveLastPrimeFiber q y A B).card : Real) =
          (Nat.primeCounting (fourFiveLastPrimeUpper q B) : Real) -
            (Nat.primeCounting (fourFiveLastPrimeLower q y A) : Real) := by
      rw [hcountNat, Nat.cast_sub hpiMono]
    have hlowerX : X0 <= fourFiveLastPrimeRealLower q y A :=
      hy.trans (fourFiveLastPrimeRealLower_ge_y q)
    have hbound := hPNT
      (fourFiveLastPrimeRealLower q y A)
      (fourFiveLastPrimeRealUpper q B) hlowerX hLU
    rw [floor_fourFiveLastPrimeRealLower,
      floor_fourFiveLastPrimeRealUpper] at hbound
    simpa only [fourFiveLastPrimeRealIntegral,
      fourFiveLastPrimeRealEndpointError, hLU, if_true,
      hcountReal] using hbound
  · have hfloor :
        ⌊fourFiveLastPrimeRealUpper q B⌋₊ <=
          ⌊fourFiveLastPrimeRealLower q y A⌋₊ := by
      exact Nat.floor_mono (le_of_not_ge hLU)
    have hnat : fourFiveLastPrimeUpper q B <=
        fourFiveLastPrimeLower q y A := by
      simpa only [floor_fourFiveLastPrimeRealUpper,
        floor_fourFiveLastPrimeRealLower] using hfloor
    have hempty :
        Finset.Ioc (fourFiveLastPrimeLower q y A)
          (fourFiveLastPrimeUpper q B) = ∅ := by
      exact Finset.Ioc_eq_empty_of_le hnat
    rw [fourFiveLastPrimeFiber_eq_primeInterval
      (fourFiveOrderedPrimePrefix_prod_pos hq), hempty]
    simp [fourFiveLastPrimeRealIntegral,
      fourFiveLastPrimeRealEndpointError, hLU]



/-! ## Quantitative fifth-log ledger -/















/-- The ordered layer estimated at exact real moving endpoints. -/
theorem abs_fourFiveOrderedPrimeLayerMass_sub_realLastPrimeIntegral_le
    {m y A B : Nat} {C X0 : Real}
    (hC : 0 < C) (hX0 : 3 <= X0) (hy : X0 <= (y : Real))
    (hPNT : ∀ a b : Real, X0 <= a → a <= b →
      abs (((Nat.primeCounting ⌊b⌋₊ : Real) -
          (Nat.primeCounting ⌊a⌋₊ : Real)) -
          (∫ v in a..b, 1 / Real.log v)) <=
        3 * C * b / Real.log a ^ 5) :
    abs ((fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) -
        fourFiveOrderedLastPrimeRealIntegralLayer m y A B) <=
      fourFiveOrderedLastPrimeRealEndpointErrorLayer C m y A B := by
  have hcardNat :=
    fourFiveOrderedPrimeLayerMass_eq_sum_lastPrimeFibers m y A B
  have hcardReal :
      (fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) =
        ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
          ((fourFiveLastPrimeFiber q y A B).card : Real) := by
    exact_mod_cast hcardNat
  rw [hcardReal]
  unfold fourFiveOrderedLastPrimeRealIntegralLayer
    fourFiveOrderedLastPrimeRealEndpointErrorLayer
  rw [← Finset.sum_sub_distrib]
  calc
    abs (∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
        (((fourFiveLastPrimeFiber q y A B).card : Real) -
          fourFiveLastPrimeRealIntegral q y A B)) <=
        ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
          abs (((fourFiveLastPrimeFiber q y A B).card : Real) -
            fourFiveLastPrimeRealIntegral q y A B) :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
        fourFiveLastPrimeRealEndpointError C q y A B := by
      apply Finset.sum_le_sum
      intro q hq
      exact abs_fourFiveLastPrimeFiber_card_sub_realIntegral_le
        hC hX0 hy hq hPNT



end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveLastPrimeContinuumDecomposition -/
section


/-!
# Exact decomposition of the last-prime/continuum bridge

The final ordered-mixture assembly deliberately exposes one analytic bridge.
This file splits that bridge into literal intermediate quantities, without
adding a hypothesis or an assumed estimate.

For a layer with `m = 0,1,2,3` preceding prime coordinates we insert

1. the physical `t`-integral with the actual reciprocal-prime product;
2. the corresponding product of continuum log-log cells, identified exactly
   with products of literal Lebesgue cell integrals;
3. the untransformed logarithmic moving-simplex integral;
4. the already constructed fixed-simplex layer `K_1,...,K_4`.

The three genuinely new interfaces are therefore the physical endpoint
change, cell aggregation (including right-endpoint/strict-face effects), and
the moving-to-fixed-simplex change of variables.  The reciprocal-prime
product replacement remains a separate interface supplied by the existing
product-measure telescope.

Every error below is the absolute value of a displayed difference.  The
`productBudgetOverrun` is the positive part left after charging the existing
moving-face budget.  Consequently the final bridge is a theorem for arbitrary
`E,M`; later quantitative work only has to show that the explicit three new
errors and the overrun have the desired size.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## Physical and cellwise intermediate layers -/





















/-! ## The literal logarithmic moving simplex -/











/-! ## Exact cell-to-Lebesgue equalities under the outer integral -/

theorem fourFivePhysicalContinuumCellLayer_zero_eq_lebesgue
    (y A B : Nat) :
    fourFivePhysicalContinuumCellLayer 0 y A B =
      fourFivePhysicalLebesgueCellLayer 0 y A B := by
  rfl

theorem fourFivePhysicalContinuumCellLayer_one_eq_lebesgue
    {y A B : Nat} (hy : 2 <= y) :
    fourFivePhysicalContinuumCellLayer 1 y A B =
      fourFivePhysicalLebesgueCellLayer 1 y A B := by
  unfold fourFivePhysicalContinuumCellLayer
    fourFivePhysicalLebesgueCellLayer
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t _ht
  exact fourFiveContinuumLogLogProductOne_eq_lebesgueCells
    (fourFiveMovingSimplexKernelOne y y
      (fourFiveRealLogCoordinate y t)) hy

theorem fourFivePhysicalContinuumCellLayer_two_eq_lebesgue
    {y A B : Nat} (hy : 2 <= y) :
    fourFivePhysicalContinuumCellLayer 2 y A B =
      fourFivePhysicalLebesgueCellLayer 2 y A B := by
  unfold fourFivePhysicalContinuumCellLayer
    fourFivePhysicalLebesgueCellLayer
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t _ht
  exact fourFiveContinuumLogLogProductTwo_eq_lebesgueCells
    (fourFiveMovingSimplexKernelTwo y y
      (fourFiveRealLogCoordinate y t)) hy

theorem fourFivePhysicalContinuumCellLayer_three_eq_lebesgue
    {y A B : Nat} (hy : 2 <= y) :
    fourFivePhysicalContinuumCellLayer 3 y A B =
      fourFivePhysicalLebesgueCellLayer 3 y A B := by
  unfold fourFivePhysicalContinuumCellLayer
    fourFivePhysicalLebesgueCellLayer
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t _ht
  exact fourFiveContinuumLogLogProductThree_eq_lebesgueCells
    (fourFiveMovingSimplexKernelThree y y
      (fourFiveRealLogCoordinate y t)) hy

/-! ## Pointwise reuse of the moving-face product telescope -/

/-- At every physical outer variable, the one-coordinate actual/cell
integrands have exactly the already-proved `2 E` loss. -/
theorem abs_fourFivePhysicalMovingProductOne_sub_cell_le
    {y B : Nat} {t : Real}
    (hy : 2 <= y) (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hyB : y <= B) :
    abs (fourFiveActualReciprocalProductOne
          (fourFiveMovingSimplexKernelOne y y
            (fourFiveRealLogCoordinate y t)) y B -
        fourFiveContinuumLogLogProductOne
          (fourFiveMovingSimplexKernelOne y y
            (fourFiveRealLogCoordinate y t)) y B) <=
      2 * fourFiveReciprocalBVError y := by
  exact abs_fourFiveMovingSimplexProductOne_sub_continuum_le
    hy le_rfl hcut hyB

/-- At every physical outer variable, the two-coordinate actual/cell
integrands have the existing `4 E M` loss. -/
theorem abs_fourFivePhysicalMovingProductTwo_sub_cell_le
    {y B : Nat} {t M : Real}
    (hy : 2 <= y) (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hyB : y <= B)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M) :
    abs (fourFiveActualReciprocalProductTwo
          (fourFiveMovingSimplexKernelTwo y y
            (fourFiveRealLogCoordinate y t)) y B -
        fourFiveContinuumLogLogProductTwo
          (fourFiveMovingSimplexKernelTwo y y
            (fourFiveRealLogCoordinate y t)) y B) <=
      4 * fourFiveReciprocalBVError y * M := by
  exact abs_fourFiveMovingSimplexProductTwo_sub_continuum_le
    hy le_rfl hcut hyB hactualMass hcontinuumMass

/-- At every physical outer variable, the three-coordinate actual/cell
integrands have the existing `6 E M^2` loss. -/
theorem abs_fourFivePhysicalMovingProductThree_sub_cell_le
    {y B : Nat} {t M : Real}
    (hy : 2 <= y) (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hyB : y <= B)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M) :
    abs (fourFiveActualReciprocalProductThree
          (fourFiveMovingSimplexKernelThree y y
            (fourFiveRealLogCoordinate y t)) y B -
        fourFiveContinuumLogLogProductThree
          (fourFiveMovingSimplexKernelThree y y
            (fourFiveRealLogCoordinate y t)) y B) <=
      6 * fourFiveReciprocalBVError y * M ^ 2 := by
  exact abs_fourFiveMovingSimplexProductThree_sub_continuum_le
    hy le_rfl hcut hyB hactualMass hcontinuumMass

/-! ## Three new exact error interfaces and the existing product interface -/

















/-! The zero-prefix layer has no product, cell-aggregation, or simplex
change-of-variables loss.  Only its literal last-prime endpoint change can
remain in the exact bridge ledger. -/



theorem fourFivePhysicalProductReplacementError_zero
    (y A B : Nat) :
    fourFivePhysicalProductReplacementError 0 y A B = 0 := by
  simp [fourFivePhysicalProductReplacementError,
    fourFivePhysicalActualMovingLayer,
    fourFivePhysicalContinuumCellLayer]

theorem fourFiveLebesgueCellAggregationError_zero
    (y A B : Nat) :
    fourFiveLebesgueCellAggregationError 0 y A B = 0 := by
  simp [fourFiveLebesgueCellAggregationError,
    fourFivePhysicalLebesgueCellLayer,
    fourFivePhysicalMovingSimplexLayer]

theorem fourFiveMovingToFixedSimplexError_zero
    (y A B : Nat) :
    fourFiveMovingToFixedSimplexError 0 y A B = 0 := by
  simp [fourFiveMovingToFixedSimplexError,
    fourFivePhysicalMovingSimplexLayer, fourFiveFixedContinuumLayer,
    fourFiveContinuumLayerOneMain, fourFiveContinuumKernelOne,
    fourFiveRealLogCoordinate]







/-! ## Pure four-stage triangle ledger -/









/-! ## Discharging the assembly bridge without a new contract -/





end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveMovingFixedSimplexIdentification -/
section


/-!
# Exact moving-simplex to fixed-simplex identification

For `T = u - (m+1) > 0`, the affine map

`s_i = 1 + T z_i`

maps the closed unit `m`-simplex bijectively onto the logarithmic moving
simplex.  Its Jacobian is `T^m`, and the transformed density is exactly
`fourFiveFixedSimplexIntegrand`.  This discharges the third residual in the
continuum bridge by equality, not by an assumed estimate.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory





theorem hasFDerivAt_fourFiveSimplexAffineMap
    (m : Nat) (T : Real) (z : Fin m -> Real) :
    HasFDerivAt (fourFiveSimplexAffineMap m T)
      (fourFiveSimplexAffineDerivative m T) z := by
  unfold fourFiveSimplexAffineMap fourFiveSimplexAffineDerivative
  simpa using
    ((hasFDerivAt_id (𝕜 := Real) z).const_smul T).const_add
    (1 : Fin m -> Real)

theorem fourFiveSimplexAffineMap_injective
    {m : Nat} {T : Real} (hT : T ≠ 0) :
    Function.Injective (fourFiveSimplexAffineMap m T) := by
  intro z w hzw
  funext i
  have hi := congrFun hzw i
  unfold fourFiveSimplexAffineMap at hi
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul] at hi
  apply (mul_left_cancel₀ hT)
  linarith

theorem abs_det_fourFiveSimplexAffineDerivative
    (m : Nat) {T : Real} (hT : 0 <= T) :
    abs (fourFiveSimplexAffineDerivative m T).det = T ^ m := by
  unfold fourFiveSimplexAffineDerivative ContinuousLinearMap.det
  rw [ContinuousLinearMap.coe_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi]
  simp only [Fintype.card_fin]
  exact abs_of_nonneg (pow_nonneg hT m)

theorem sum_fourFiveSimplexAffineMap
    (m : Nat) (T : Real) (z : Fin m -> Real) :
    (∑ i, fourFiveSimplexAffineMap m T z i) =
      (m : Real) + T * ∑ i, z i := by
  unfold fourFiveSimplexAffineMap
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, mul_one]

/-- The affine image of the fixed simplex is exactly the moving simplex. -/
theorem image_fourFiveClosedSimplex_affine_eq_movingSimplex
    {m : Nat} {u : Real} (hT : 0 < u - (m + 1 : Nat)) :
    fourFiveSimplexAffineMap m (u - (m + 1 : Nat)) ''
        fourFiveClosedSimplex m =
      fourFiveLogarithmicMovingSimplex m u := by
  let T : Real := u - (m + 1 : Nat)
  have hT' : 0 < T := hT
  ext s
  constructor
  · rintro ⟨z, hz, rfl⟩
    apply And.intro
    · intro i
      unfold fourFiveSimplexAffineMap
      simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      have := mul_nonneg hT'.le (hz.1 i)
      linarith
    · rw [sum_fourFiveSimplexAffineMap]
      have hmul := mul_le_mul_of_nonneg_left hz.2 hT'.le
      dsimp [T] at hmul ⊢
      push_cast at hmul ⊢
      linarith
  · intro hs
    let z : Fin m -> Real := fun i => (s i - 1) / T
    refine ⟨z, ?_, ?_⟩
    · constructor
      · intro i
        dsimp [z]
        exact div_nonneg (sub_nonneg.mpr (hs.1 i)) hT'.le
      · change (∑ i, (s i - 1) / T) <= 1
        rw [← Finset.sum_div, div_le_iff₀ hT']
        have hsum : (∑ i, (s i - 1)) =
            (∑ i, s i) - (m : Real) := by
          rw [Finset.sum_sub_distrib]
          simp
        rw [hsum]
        dsimp [T]
        push_cast
        linarith [hs.2]
    · funext i
      unfold fourFiveSimplexAffineMap
      simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [z]
      rw [mul_div_cancel₀ (s i - 1) hT'.ne']
      ring

/-- Pointwise Jacobian-density identity for the affine substitution. -/
theorem fourFive_movingSimplexIntegrand_affine
    {m : Nat} {u : Real} (_hT : 0 < u - (m + 1 : Nat))
    (z : Fin m -> Real) :
    (u - (m + 1 : Nat)) ^ m *
        fourFiveLogarithmicMovingSimplexIntegrand m u
          (fourFiveSimplexAffineMap m (u - (m + 1 : Nat)) z) =
      fourFiveFixedSimplexIntegrand m (u - (m + 1 : Nat)) z := by
  let T : Real := u - (m + 1 : Nat)
  have hsum := sum_fourFiveSimplexAffineMap m T z
  have hslack :
      u - ((m : Real) + T * ∑ i, z i) =
        1 + T * (1 - ∑ i, z i) := by
    dsimp [T]
    push_cast
    ring
  change T ^ m *
      fourFiveLogarithmicMovingSimplexIntegrand m u
        (fourFiveSimplexAffineMap m T z) =
    fourFiveFixedSimplexIntegrand m T z
  unfold fourFiveLogarithmicMovingSimplexIntegrand
  rw [hsum, hslack]
  unfold fourFiveFixedSimplexIntegrand fourFiveSimplexDenominator
    fourFiveSimplexFactorProduct fourFiveSimplexRemainderFactor
    fourFiveSimplexAffineMap
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]

/-- Exact identification of the literal moving kernel with the existing
fixed-simplex kernel whenever `T = u-(m+1)` is positive. -/
theorem fourFiveLogarithmicMovingSimplexKernel_eq_fixedSimplexKernel
    {m : Nat} {u : Real} (hT : 0 < u - (m + 1 : Nat)) :
    fourFiveLogarithmicMovingSimplexKernel m u =
      fourFiveFixedSimplexKernel m (u - (m + 1 : Nat)) := by
  let T : Real := u - (m + 1 : Nat)
  have hT' : 0 < T := hT
  let f := fourFiveSimplexAffineMap m T
  let f' := fourFiveSimplexAffineDerivative m T
  have himage : f '' fourFiveClosedSimplex m =
      fourFiveLogarithmicMovingSimplex m u := by
    exact image_fourFiveClosedSimplex_affine_eq_movingSimplex hT
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul
    volume (isClosed_fourFiveClosedSimplex m).measurableSet
    (fun z _hz =>
      (hasFDerivAt_fourFiveSimplexAffineMap m T z).hasFDerivWithinAt)
    (fourFiveSimplexAffineMap_injective hT'.ne').injOn
    (fourFiveLogarithmicMovingSimplexIntegrand m u)
  unfold fourFiveLogarithmicMovingSimplexKernel
    fourFiveFixedSimplexKernel
  rw [← himage, hchange]
  apply setIntegral_congr_fun
    (isClosed_fourFiveClosedSimplex m).measurableSet
  intro z _hz
  change abs (fourFiveSimplexAffineDerivative m T).det *
      fourFiveLogarithmicMovingSimplexIntegrand m u
        (fourFiveSimplexAffineMap m T z) =
    fourFiveFixedSimplexIntegrand m T z
  rw [abs_det_fourFiveSimplexAffineDerivative m hT'.le]
  exact fourFive_movingSimplexIntegrand_affine hT z

/-! ## The four physical layer identities -/



theorem fourFivePhysicalMovingSimplexLayer_one_eq_fixed
    {y A B : Nat}
    (hu : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      2 < fourFiveRealLogCoordinate y t) :
    fourFivePhysicalMovingSimplexLayer 1 y A B =
      fourFiveFixedContinuumLayer 1 y A B := by
  unfold fourFivePhysicalMovingSimplexLayer fourFiveFixedContinuumLayer
    fourFiveContinuumLayerTwoMain fourFiveContinuumKernelTwo
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t ht
  exact fourFiveLogarithmicMovingSimplexKernel_eq_fixedSimplexKernel
    (m := 1) (u := fourFiveRealLogCoordinate y t) (by
      norm_num
      linarith [hu t ht])

theorem fourFivePhysicalMovingSimplexLayer_two_eq_fixed
    {y A B : Nat}
    (hu : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      3 < fourFiveRealLogCoordinate y t) :
    fourFivePhysicalMovingSimplexLayer 2 y A B =
      fourFiveFixedContinuumLayer 2 y A B := by
  unfold fourFivePhysicalMovingSimplexLayer fourFiveFixedContinuumLayer
    fourFiveContinuumLayerThreeMain fourFiveContinuumKernelThree
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t ht
  exact fourFiveLogarithmicMovingSimplexKernel_eq_fixedSimplexKernel
    (m := 2) (u := fourFiveRealLogCoordinate y t) (by
      norm_num
      linarith [hu t ht])

theorem fourFivePhysicalMovingSimplexLayer_three_eq_fixed
    {y A B : Nat}
    (hu : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      4 < fourFiveRealLogCoordinate y t) :
    fourFivePhysicalMovingSimplexLayer 3 y A B =
      fourFiveFixedContinuumLayer 3 y A B := by
  unfold fourFivePhysicalMovingSimplexLayer fourFiveFixedContinuumLayer
    fourFiveContinuumLayerFourMain fourFiveContinuumKernelFour
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t ht
  exact fourFiveLogarithmicMovingSimplexKernel_eq_fixedSimplexKernel
    (m := 3) (u := fourFiveRealLogCoordinate y t) (by
      norm_num
      linarith [hu t ht])

theorem fourFiveMovingToFixedSimplexError_one_eq_zero
    {y A B : Nat}
    (hu : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      2 < fourFiveRealLogCoordinate y t) :
    fourFiveMovingToFixedSimplexError 1 y A B = 0 := by
  unfold fourFiveMovingToFixedSimplexError
  rw [fourFivePhysicalMovingSimplexLayer_one_eq_fixed hu, sub_self, abs_zero]

theorem fourFiveMovingToFixedSimplexError_two_eq_zero
    {y A B : Nat}
    (hu : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      3 < fourFiveRealLogCoordinate y t) :
    fourFiveMovingToFixedSimplexError 2 y A B = 0 := by
  unfold fourFiveMovingToFixedSimplexError
  rw [fourFivePhysicalMovingSimplexLayer_two_eq_fixed hu, sub_self, abs_zero]

theorem fourFiveMovingToFixedSimplexError_three_eq_zero
    {y A B : Nat}
    (hu : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      4 < fourFiveRealLogCoordinate y t) :
    fourFiveMovingToFixedSimplexError 3 y A B = 0 := by
  unfold fourFiveMovingToFixedSimplexError
  rw [fourFivePhysicalMovingSimplexLayer_three_eq_fixed hu, sub_self, abs_zero]

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveMovingFaceCellOscillation -/
section


/-!
# Log-log cells at the strict moving face

The continuum replacement in the four/five chamber is a finite collection
of the paper's literal cells `(n-1,n]`, with measure `dx/(x log x)`.  This
file proves the right-endpoint quadrature estimate for the one-dimensional
conditional moving-face kernel.

There are two contributions.  On cells whose right endpoint is active, the
reciprocal kernel is increasing and the cell oscillations telescope to at
most one.  There is at most one further cell whose interior is active while
its right endpoint is inactive; that unique strict-face cell costs at most
one.  Thus the total oscillation envelope is at most two.  Since every
paper cell has mass at most

`delta_A = 1 / (A log A)`,

the finite cell quadrature defect is at most `2 delta_A`.  No limiting mesh
or convergence hypothesis occurs.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## The real conditional moving face -/







theorem fourFiveRealLogCoordinate_mono
    {y : Nat} (hy : 2 <= y) {a b : Real}
    (ha : 0 < a) (hab : a <= b) :
    fourFiveRealLogCoordinate y a <=
      fourFiveRealLogCoordinate y b := by
  have hylog : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hlog : Real.log a <= Real.log b :=
    Real.log_le_log ha hab
  unfold fourFiveRealLogCoordinate
  exact (div_le_div_iff_of_pos_right hylog).mpr hlog

theorem fourFiveRealMovingFaceReciprocal_mono
    {y : Nat} (hy : 2 <= y) {u c a b : Real}
    (ha : 0 < a) (hab : a <= b)
    (hbface : fourFiveRealLogCoordinate y b < u - c - 1) :
    fourFiveRealMovingFaceReciprocal y u c a <=
      fourFiveRealMovingFaceReciprocal y u c b := by
  have hcoord := fourFiveRealLogCoordinate_mono hy ha hab
  have hdenB : 0 < u - c - fourFiveRealLogCoordinate y b := by
    linarith
  have hdenA : 0 < u - c - fourFiveRealLogCoordinate y a := by
    linarith
  unfold fourFiveRealMovingFaceReciprocal
  exact (inv_le_inv₀ hdenA hdenB).mpr (by linarith)

theorem fourFiveRealMovingFaceReciprocal_nonneg_le_one
    {y : Nat} {u c x : Real}
    (hface : fourFiveRealLogCoordinate y x < u - c - 1) :
    0 <= fourFiveRealMovingFaceReciprocal y u c x ∧
      fourFiveRealMovingFaceReciprocal y u c x <= 1 := by
  have hden : 1 < u - c - fourFiveRealLogCoordinate y x := by
    linarith
  constructor
  · unfold fourFiveRealMovingFaceReciprocal
    exact inv_nonneg.mpr (zero_le_one.trans hden.le)
  · unfold fourFiveRealMovingFaceReciprocal
    simpa only [inv_one] using
      (inv_le_inv₀ (zero_lt_one.trans hden) zero_lt_one).mpr hden.le

theorem fourFiveRealMovingFaceKernel_nonneg_le_one
    {A y : Nat} {u c x : Real} :
    0 <= fourFiveRealMovingFaceKernel A y u c x ∧
      fourFiveRealMovingFaceKernel A y u c x <= 1 := by
  unfold fourFiveRealMovingFaceKernel
  split_ifs with h
  · exact fourFiveRealMovingFaceReciprocal_nonneg_le_one h.2
  · exact ⟨le_rfl, zero_le_one⟩

theorem measurable_fourFiveRealLogCoordinate (y : Nat) :
    Measurable (fourFiveRealLogCoordinate y) := by
  unfold fourFiveRealLogCoordinate
  exact Real.measurable_log.div measurable_const

theorem measurable_fourFiveRealMovingFaceKernel
    (A y : Nat) (u c : Real) :
    Measurable (fourFiveRealMovingFaceKernel A y u c) := by
  have hcoord := measurable_fourFiveRealLogCoordinate y
  have hactive : MeasurableSet
      {x : Real | (A : Real) < x ∧
        fourFiveRealLogCoordinate y x < u - c - 1} :=
    measurableSet_Ioi.inter (hcoord measurableSet_Iio)
  have hrecip : Measurable
      (fourFiveRealMovingFaceReciprocal y u c) := by
    unfold fourFiveRealMovingFaceReciprocal
    exact ((measurable_const.sub measurable_const).sub hcoord).inv
  unfold fourFiveRealMovingFaceKernel
  exact Measurable.ite hactive hrecip measurable_const

theorem measurable_fourFiveLogLogLebesgueDensity :
    Measurable fourFiveLogLogLebesgueDensity := by
  unfold fourFiveLogLogLebesgueDensity
  exact measurable_const.div
    (measurable_id.mul Real.measurable_log)

theorem fourFiveRealMovingFaceKernel_natCast
    {A y n : Nat} {u c : Real} :
    fourFiveRealMovingFaceKernel A y u c (n : Real) =
      fourFiveMovingFaceKernel A y u c n := by
  unfold fourFiveRealMovingFaceKernel fourFiveMovingFaceKernel
    fourFiveRealMovingFaceReciprocal
  by_cases hAn : A < n
  · have hcast : (A : Real) < (n : Real) := by exact_mod_cast hAn
    simp [hAn, hcast]
  · have hcast : ¬(A : Real) < (n : Real) := by exact_mod_cast hAn
    simp [hAn, hcast]

/-! ## The unique cell crossed by the strict face -/







/-- A crossed strict-face cell is the displayed distinguished cell.  This
is the explicit form used in the oscillation envelope below. -/
theorem fourFiveMovingFaceStrictCell_eq_index
    {A Y y n : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y)
    (hnface : fourFiveMovingFaceStrictCell y n u c) :
    n = fourFiveMovingFaceStrictCellIndex A Y y u c := by
  let R := fourFiveMovingFaceCutoff A Y y u c
  have hnData := Finset.mem_Ioc.mp hn
  have hnInactive : ¬ n <= R := by
    intro hnR
    have hactive :=
      (fourFiveMovingFace_active_iff_le_cutoff hy hyA hn).mpr hnR
    linarith [hactive, hnface.2]
  by_cases hRA : R <= A
  · have hnPred : n - 1 <= A := by
      by_contra hnot
      have hAleft : A < n - 1 := by omega
      have hn1mem : n - 1 ∈ Finset.Ioc A Y :=
        Finset.mem_Ioc.mpr ⟨hAleft, by omega⟩
      have hn1R :=
        (fourFiveMovingFace_active_iff_le_cutoff hy hyA hn1mem).mp
          hnface.1
      omega
    have hnEq : n = A + 1 := by omega
    unfold fourFiveMovingFaceStrictCellIndex
    dsimp [R] at hRA ⊢
    rw [max_eq_left]
    · exact hnEq
    · omega
  · have hAR : A < R := by omega
    have hRn : R < n := by omega
    have hAleft : A < n - 1 := by omega
    have hn1mem : n - 1 ∈ Finset.Ioc A Y :=
      Finset.mem_Ioc.mpr ⟨hAleft, by omega⟩
    have hn1R :=
      (fourFiveMovingFace_active_iff_le_cutoff hy hyA hn1mem).mp
        hnface.1
    have hnEq : n = R + 1 := by omega
    unfold fourFiveMovingFaceStrictCellIndex
    dsimp [R] at hAR hnEq ⊢
    rw [max_eq_right]
    · exact hnEq
    · omega

/-! ## A two-unit finite oscillation envelope -/









theorem fourFiveMovingFaceCellOscillationEnvelope_nonneg
    {A Y y n : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y) :
    0 <= fourFiveMovingFaceCellOscillationEnvelope A Y y u c n := by
  let R := fourFiveMovingFaceCutoff A Y y u c
  let g := fun k : Nat =>
    fourFiveRealMovingFaceReciprocal y u c (k : Real)
  have hnData := Finset.mem_Ioc.mp hn
  by_cases hnR : n <= R
  · have hface :=
      (fourFiveMovingFace_active_iff_le_cutoff hy hyA hn).mpr hnR
    have hn1pos : 0 < ((n - 1 : Nat) : Real) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hmono : g (n - 1) <= g n := by
      exact fourFiveRealMovingFaceReciprocal_mono hy hn1pos
        (by exact_mod_cast Nat.sub_le n 1) (by simpa [g] using hface)
    unfold fourFiveMovingFaceCellOscillationEnvelope
    dsimp [R, g]
    rw [if_pos ⟨hnData.1, hnR⟩]
    split_ifs <;> linarith
  · unfold fourFiveMovingFaceCellOscillationEnvelope
    dsimp [R, g]
    rw [if_neg (fun h => hnR h.2)]
    split_ifs <;> norm_num

theorem sum_fourFiveMovingFaceCellOscillationEnvelope_le_two
    {A Y y : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A) (_hAY : A <= Y) :
    (∑ n ∈ Finset.Ioc A Y,
      fourFiveMovingFaceCellOscillationEnvelope A Y y u c n) <= 2 := by
  classical
  let R := fourFiveMovingFaceCutoff A Y y u c
  let g := fun k : Nat =>
    fourFiveRealMovingFaceReciprocal y u c (k : Real)
  let J := fourFiveMovingFaceStrictCellIndex A Y y u c
  have hRY : R <= Y := by
    dsimp [R]
    exact Nat.findGreatest_le Y
  have hinteriorRewrite :
      (∑ n ∈ Finset.Ioc A Y,
          if A < n ∧ n <= R then g n - g (n - 1) else 0) =
        ∑ n ∈ Finset.Ioc A R, (g n - g (n - 1)) := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  have hboundary :
      (∑ n ∈ Finset.Ioc A Y, if n = J then (1 : Real) else 0) <= 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have hinterior :
      (∑ n ∈ Finset.Ioc A R, (g n - g (n - 1))) <= 1 := by
    by_cases hAR : A < R
    · have hRpos : 0 < R := by omega
      have hPR : A < R ∧
          fourFiveLogCoordinate y R < u - c - 1 :=
        Nat.findGreatest_of_ne_zero rfl hRpos.ne'
      have hApos : 0 < (A : Real) := by
        exact_mod_cast (show 0 < A by omega)
      have hcoordAR : fourFiveLogCoordinate y A <=
          fourFiveLogCoordinate y R :=
        fourFiveLogCoordinate_mono hy (by omega) hAR.le
      have hgA : 0 <= g A := by
        apply (fourFiveRealMovingFaceReciprocal_nonneg_le_one
          (y := y) (u := u) (c := c) (x := (A : Real)) ?_).1
        simpa only [fourFiveRealLogCoordinate_natCast] using
          hcoordAR.trans_lt hPR.2
      have hgR : g R <= 1 := by
        apply (fourFiveRealMovingFaceReciprocal_nonneg_le_one
          (y := y) (u := u) (c := c) (x := (R : Real)) ?_).2
        simpa only [fourFiveRealLogCoordinate_natCast] using hPR.2
      calc
        (∑ n ∈ Finset.Ioc A R, (g n - g (n - 1))) =
            ∑ k ∈ Finset.Ico A R, (g (k + 1) - g k) := by
          simpa [Nat.add_sub_cancel] using
            (Erdos390.Full.FriableAsymptotic.sum_Ioc_shift
              (fun n => g n - g (n - 1)) (z := A) (y := R))
        _ = g R - g A := Finset.sum_Ico_sub g hAR.le
        _ <= 1 := by linarith
    · have hRA : R <= A := by omega
      have hempty : Finset.Ioc A R = ∅ := Finset.Ioc_eq_empty_of_le hRA
      rw [hempty]
      norm_num
  unfold fourFiveMovingFaceCellOscillationEnvelope
  dsimp [R, g, J]
  rw [Finset.sum_add_distrib, hinteriorRewrite]
  linarith





/-! ## Pointwise right-endpoint control -/

theorem abs_fourFiveMovingFaceKernel_nat_sub_real_le_envelope
    {A Y y n : Nat} {u c x : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y)
    (hx : x ∈ Set.Ioc (((n - 1 : Nat) : Real)) (n : Real)) :
    |fourFiveMovingFaceKernel A y u c n -
        fourFiveRealMovingFaceKernel A y u c x| <=
      fourFiveMovingFaceCellOscillationEnvelope A Y y u c n := by
  let R := fourFiveMovingFaceCutoff A Y y u c
  let g := fun z : Real => fourFiveRealMovingFaceReciprocal y u c z
  have hnData := Finset.mem_Ioc.mp hn
  have hAnReal : (A : Real) < (n : Real) := by
    exact_mod_cast hnData.1
  have hxA : (A : Real) < x := by
    have hAle : A <= n - 1 := by omega
    exact (by exact_mod_cast hAle : (A : Real) <= ((n - 1 : Nat) : Real))
      |>.trans_lt hx.1
  have hn1pos : 0 < ((n - 1 : Nat) : Real) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hxpos : 0 < x := hn1pos.trans hx.1
  have hcoordLeft : fourFiveLogCoordinate y (n - 1) <=
      fourFiveRealLogCoordinate y x := by
    have h := fourFiveRealLogCoordinate_mono hy hn1pos hx.1.le
    simpa only [fourFiveRealLogCoordinate_natCast] using h
  have hcoordRight : fourFiveRealLogCoordinate y x <=
      fourFiveLogCoordinate y n := by
    have h := fourFiveRealLogCoordinate_mono hy hxpos hx.2
    simpa only [fourFiveRealLogCoordinate_natCast] using h
  by_cases hnface : fourFiveLogCoordinate y n < u - c - 1
  · have hnR :=
      (fourFiveMovingFace_active_iff_le_cutoff hy hyA hn).mp hnface
    have hxface : fourFiveRealLogCoordinate y x < u - c - 1 :=
      hcoordRight.trans_lt hnface
    have hleftFace : fourFiveLogCoordinate y (n - 1) < u - c - 1 :=
      hcoordLeft.trans_lt hxface
    have hgLeftX : g ((n - 1 : Nat) : Real) <= g x :=
      fourFiveRealMovingFaceReciprocal_mono hy hn1pos hx.1.le hxface
    have hgXRight : g x <= g (n : Real) :=
      fourFiveRealMovingFaceReciprocal_mono hy hxpos hx.2
        (by simpa only [fourFiveRealLogCoordinate_natCast] using hnface)
    have hdiffNonneg : 0 <= g (n : Real) - g x := sub_nonneg.mpr hgXRight
    have hbound :
        |g (n : Real) - g x| <=
          g (n : Real) - g ((n - 1 : Nat) : Real) := by
      rw [abs_of_nonneg hdiffNonneg]
      linarith
    have hnfaceReal :
        fourFiveRealLogCoordinate y (n : Real) < u - c - 1 := by
      simpa only [fourFiveRealLogCoordinate_natCast] using hnface
    rw [← fourFiveRealMovingFaceKernel_natCast
      (A := A) (y := y) (n := n) (u := u) (c := c)]
    simp only [fourFiveRealMovingFaceKernel,
      if_pos (show (A : Real) < (n : Real) ∧
        fourFiveRealLogCoordinate y (n : Real) < u - c - 1 from
          ⟨hAnReal, hnfaceReal⟩),
      if_pos (show (A : Real) < x ∧
        fourFiveRealLogCoordinate y x < u - c - 1 from
          ⟨hxA, hxface⟩)]
    unfold fourFiveMovingFaceCellOscillationEnvelope
    dsimp [R]
    rw [if_pos ⟨hnData.1, hnR⟩]
    have hcharge :
        0 <=
          (if n = fourFiveMovingFaceStrictCellIndex A Y y u c then
            (1 : Real) else 0) := by
      split_ifs <;> norm_num
    exact hbound.trans (le_add_of_nonneg_right hcharge)
  · have hnR : ¬ n <= R :=
      mt (fourFiveMovingFace_active_iff_le_cutoff hy hyA hn).mpr hnface
    by_cases hxface : fourFiveRealLogCoordinate y x < u - c - 1
    · have hstrict : fourFiveMovingFaceStrictCell y n u c := by
        constructor
        · exact hcoordLeft.trans_lt hxface
        · exact le_of_not_gt hnface
      have hnJ := fourFiveMovingFaceStrictCell_eq_index hy hyA hn hstrict
      have hkbound := fourFiveRealMovingFaceReciprocal_nonneg_le_one
        (y := y) (u := u) (c := c) (x := x) hxface
      rw [← fourFiveRealMovingFaceKernel_natCast
        (A := A) (y := y) (n := n) (u := u) (c := c)]
      simp only [fourFiveRealMovingFaceKernel,
        if_neg (fun h : (A : Real) < (n : Real) ∧
            fourFiveRealLogCoordinate y (n : Real) < u - c - 1 =>
          hnface (by
          simpa only [fourFiveRealLogCoordinate_natCast] using h.2)),
        if_pos (show (A : Real) < x ∧
          fourFiveRealLogCoordinate y x < u - c - 1 from
            ⟨hxA, hxface⟩),
        zero_sub, abs_neg]
      unfold fourFiveMovingFaceCellOscillationEnvelope
      dsimp [R]
      rw [if_neg (fun h => hnR h.2), if_pos hnJ]
      simpa [abs_of_nonneg hkbound.1] using hkbound.2
    · rw [← fourFiveRealMovingFaceKernel_natCast
        (A := A) (y := y) (n := n) (u := u) (c := c)]
      simp only [fourFiveRealMovingFaceKernel,
        if_neg (fun h : (A : Real) < (n : Real) ∧
            fourFiveRealLogCoordinate y (n : Real) < u - c - 1 =>
          hnface (by
          simpa only [fourFiveRealLogCoordinate_natCast] using h.2)),
        if_neg (fun h : (A : Real) < x ∧
            fourFiveRealLogCoordinate y x < u - c - 1 =>
          hxface h.2),
        sub_zero, abs_zero]
      exact fourFiveMovingFaceCellOscillationEnvelope_nonneg
        (u := u) (c := c) hy hyA hn

/-! ## The mesh is derived from the literal paper cells -/



theorem fourFiveLogLogCellMeshBound_pos
    {A : Nat} (hA : 2 <= A) :
    0 < fourFiveLogLogCellMeshBound A := by
  have hAreal : 0 < (A : Real) := by positivity
  have hlog : 0 < Real.log (A : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  unfold fourFiveLogLogCellMeshBound
  positivity

theorem fourFiveLogLogLebesgueDensity_le_meshBound
    {A n : Nat} {x : Real} (hA : 2 <= A) (hAn : A < n)
    (hx : x ∈ Set.Icc (((n - 1 : Nat) : Real)) (n : Real)) :
    0 <= fourFiveLogLogLebesgueDensity x ∧
      fourFiveLogLogLebesgueDensity x <= fourFiveLogLogCellMeshBound A := by
  have hAn1 : A <= n - 1 := by omega
  have hAx : (A : Real) <= x :=
    (by exact_mod_cast hAn1 : (A : Real) <= ((n - 1 : Nat) : Real))
      |>.trans hx.1
  have hApos : 0 < (A : Real) := by positivity
  have hxpos : 0 < x := hApos.trans_le hAx
  have hlogA : 0 < Real.log (A : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogmono : Real.log (A : Real) <= Real.log x :=
    Real.log_le_log hApos hAx
  have hlogx : 0 < Real.log x := hlogA.trans_le hlogmono
  have hdenle :
      (A : Real) * Real.log (A : Real) <= x * Real.log x := by
    exact mul_le_mul hAx hlogmono hlogA.le hxpos.le
  unfold fourFiveLogLogLebesgueDensity fourFiveLogLogCellMeshBound
  constructor
  · positivity
  · exact one_div_le_one_div_of_le (mul_pos hApos hlogA) hdenle



theorem fourFiveLogLogLebesgueCellAtom_nonneg
    {A n : Nat} (hA : 2 <= A) (hAn : A < n) :
    0 <= fourFiveLogLogLebesgueCellAtom n := by
  rw [← fourFiveLogLogCell_eq_lebesgueCell (by omega)]
  have hanchored := fourFiveAnchoredLogLogCellAtom_nonneg
    (A := A) (n := n) hA
  simpa [fourFiveAnchoredLogLogCellAtom, hAn] using hanchored

theorem sum_abs_fourFiveLogLogLebesgueCellAtom_eq_sum
    {A Y : Nat} (hA : 2 <= A) :
    (∑ n ∈ Finset.Ioc A Y, |fourFiveLogLogLebesgueCellAtom n|) =
      ∑ n ∈ Finset.Ioc A Y, fourFiveLogLogLebesgueCellAtom n := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [abs_of_nonneg (fourFiveLogLogLebesgueCellAtom_nonneg hA
    (Finset.mem_Ioc.mp hn).1)]

theorem intervalIntegrable_fourFiveDensity_mul_realMovingFace_cell
    {A Y y n : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y) :
    IntervalIntegrable
      (fun x : Real => fourFiveLogLogLebesgueDensity x *
        fourFiveRealMovingFaceKernel A y u c x)
      volume (((n - 1 : Nat) : Real)) (n : Real) := by
  have hA : 2 <= A := hy.trans hyA
  have hab : (((n - 1 : Nat) : Real)) <= (n : Real) := by
    exact_mod_cast Nat.sub_le n 1
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  let mu : Measure Real :=
    volume.restrict
      (Set.Icc (((n - 1 : Nat) : Real)) (n : Real))
  have hdelta0 : 0 <= fourFiveLogLogCellMeshBound A :=
    (fourFiveLogLogCellMeshBound_pos hA).le
  have hconst : Integrable
      (fun _ : Real => fourFiveLogLogCellMeshBound A) mu := by
    exact integrable_const _
  have hmeas : Measurable
      (fun x : Real => fourFiveLogLogLebesgueDensity x *
        fourFiveRealMovingFaceKernel A y u c x) :=
    measurable_fourFiveLogLogLebesgueDensity.mul
      (measurable_fourFiveRealMovingFaceKernel A y u c)
  apply hconst.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  have hdensity := fourFiveLogLogLebesgueDensity_le_meshBound hA
    (Finset.mem_Ioc.mp hn).1 hx
  have hkernel := fourFiveRealMovingFaceKernel_nonneg_le_one
    (A := A) (y := y) (u := u) (c := c) (x := x)
  rw [abs_of_nonneg hdensity.1, abs_of_nonneg hkernel.1]
  calc
    fourFiveLogLogLebesgueDensity x *
        fourFiveRealMovingFaceKernel A y u c x <=
      fourFiveLogLogCellMeshBound A *
        fourFiveRealMovingFaceKernel A y u c x :=
      mul_le_mul_of_nonneg_right hdensity.2 hkernel.1
    _ <= fourFiveLogLogCellMeshBound A * 1 :=
      mul_le_mul_of_nonneg_left hkernel.2 hdelta0
    _ = fourFiveLogLogCellMeshBound A := mul_one _

/-- A uniformly bounded function can be integrated against one literal
log-log cell at the exact cost `cellMass * bound`.  The function itself need
not be supplied with a separate integrability hypothesis. -/
theorem abs_fourFiveLogLogWeightedCellIntegral_le_atom_mul
    {A n : Nat} {g : Real -> Real} {R : Real}
    (hA : 2 <= A) (hAn : A < n) (_hR : 0 <= R)
    (hg : ∀ x ∈ Set.Ioc (((n - 1 : Nat) : Real)) (n : Real),
      |g x| <= R) :
    |∫ x in (((n - 1 : Nat) : Real))..(n : Real),
        fourFiveLogLogLebesgueDensity x * g x| <=
      fourFiveLogLogLebesgueCellAtom n * R := by
  have hab : (((n - 1 : Nat) : Real)) <= (n : Real) := by
    exact_mod_cast Nat.sub_le n 1
  have hleft : (1 : Real) < ((n - 1 : Nat) : Real) := by
    exact_mod_cast (show 1 < n - 1 by omega)
  have hdensity : IntervalIntegrable fourFiveLogLogLebesgueDensity
      volume (((n - 1 : Nat) : Real)) (n : Real) :=
    (continuousOn_fourFiveLogLogLebesgueDensity hleft)
      |>.intervalIntegrable_of_Icc hab
  have hmajor : IntervalIntegrable
      (fun x : Real => fourFiveLogLogLebesgueDensity x * R)
      volume (((n - 1 : Nat) : Real)) (n : Real) :=
    hdensity.mul_const R
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun x : Real => fourFiveLogLogLebesgueDensity x * g x)
    (g := fun x : Real => fourFiveLogLogLebesgueDensity x * R)
    hab (by
      filter_upwards with x
      intro hx
      rw [Real.norm_eq_abs, abs_mul]
      have hdensityNonneg :=
        (fourFiveLogLogLebesgueDensity_le_meshBound hA hAn
          (Set.Ioc_subset_Icc_self hx)).1
      rw [abs_of_nonneg hdensityNonneg]
      exact mul_le_mul_of_nonneg_left (hg x hx) hdensityNonneg) hmajor
  rw [intervalIntegral.integral_mul_const] at hnorm
  simpa only [fourFiveLogLogLebesgueCellAtom, Real.norm_eq_abs] using hnorm

/-- Finite union of paper cells: an `R`-bounded function costs the total
log-log cell mass times `R`. -/
theorem abs_sum_fourFiveLogLogWeightedCellIntegrals_le_mass_mul
    {A Y : Nat} {g : Real -> Real} {M R : Real}
    (hA : 2 <= A) (_hAY : A <= Y) (hR : 0 <= R)
    (hmass : (∑ n ∈ Finset.Ioc A Y,
      fourFiveLogLogLebesgueCellAtom n) <= M)
    (hg : ∀ n ∈ Finset.Ioc A Y,
      ∀ x ∈ Set.Ioc (((n - 1 : Nat) : Real)) (n : Real),
        |g x| <= R) :
    |∑ n ∈ Finset.Ioc A Y,
        ∫ x in (((n - 1 : Nat) : Real))..(n : Real),
          fourFiveLogLogLebesgueDensity x * g x| <= M * R := by
  have hM : 0 <= M := by
    have hsum0 : 0 <= (∑ n ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom n) := by
      apply Finset.sum_nonneg
      intro n hn
      rw [← fourFiveLogLogCell_eq_lebesgueCell (by
        have hnA := (Finset.mem_Ioc.mp hn).1
        omega)]
      have hnA := (Finset.mem_Ioc.mp hn).1
      simpa [fourFiveAnchoredLogLogCellAtom, hnA] using
        (fourFiveAnchoredLogLogCellAtom_nonneg
          (A := A) (n := n) hA)
    exact hsum0.trans hmass
  calc
    |∑ n ∈ Finset.Ioc A Y,
        ∫ x in (((n - 1 : Nat) : Real))..(n : Real),
          fourFiveLogLogLebesgueDensity x * g x| <=
      ∑ n ∈ Finset.Ioc A Y,
        |∫ x in (((n - 1 : Nat) : Real))..(n : Real),
          fourFiveLogLogLebesgueDensity x * g x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ n ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom n * R := by
      apply Finset.sum_le_sum
      intro n hn
      exact abs_fourFiveLogLogWeightedCellIntegral_le_atom_mul hA
        (Finset.mem_Ioc.mp hn).1 hR (hg n hn)
    _ = (∑ n ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom n) * R := by
      rw [Finset.sum_mul]
    _ <= M * R := mul_le_mul_of_nonneg_right hmass hR

/-! ## The finite one-dimensional quadrature defect -/



/-- On every paper cell, the signed integral above is exactly the
right-endpoint mass times the sampled kernel minus the varying real-kernel
integral. -/
theorem fourFiveLebesgueCell_sample_sub_real_eq_defect
    {A Y y n : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y) :
    fourFiveLogLogLebesgueCellAtom n *
          fourFiveMovingFaceKernel A y u c n -
        (∫ x in (((n - 1 : Nat) : Real))..(n : Real),
          fourFiveLogLogLebesgueDensity x *
            fourFiveRealMovingFaceKernel A y u c x) =
      fourFiveMovingFaceLebesgueCellDefect A Y y u c n := by
  have hleft : (1 : Real) < ((n - 1 : Nat) : Real) := by
    exact_mod_cast (show 1 < n - 1 by
      have hnA := (Finset.mem_Ioc.mp hn).1
      omega)
  have hab : (((n - 1 : Nat) : Real)) <= (n : Real) := by
    exact_mod_cast Nat.sub_le n 1
  have hdensity : IntervalIntegrable fourFiveLogLogLebesgueDensity
      volume (((n - 1 : Nat) : Real)) (n : Real) :=
    (continuousOn_fourFiveLogLogLebesgueDensity hleft)
      |>.intervalIntegrable_of_Icc hab
  have hsample : IntervalIntegrable
      (fun x : Real => fourFiveLogLogLebesgueDensity x *
        fourFiveMovingFaceKernel A y u c n)
      volume (((n - 1 : Nat) : Real)) (n : Real) :=
    hdensity.mul_const _
  have hreal :=
    intervalIntegrable_fourFiveDensity_mul_realMovingFace_cell
      (u := u) (c := c) hy hyA hn
  unfold fourFiveLogLogLebesgueCellAtom
    fourFiveMovingFaceLebesgueCellDefect
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub hsample hreal]
  apply intervalIntegral.integral_congr
  intro x _hx
  ring

theorem abs_fourFiveMovingFaceLebesgueCellDefect_le
    {A Y y n : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hn : n ∈ Finset.Ioc A Y) :
    |fourFiveMovingFaceLebesgueCellDefect A Y y u c n| <=
      fourFiveLogLogCellMeshBound A *
        fourFiveMovingFaceCellOscillationEnvelope A Y y u c n := by
  have hA : 2 <= A := hy.trans hyA
  have henv0 := fourFiveMovingFaceCellOscillationEnvelope_nonneg
    (u := u) (c := c) hy hyA hn
  have hab : (((n - 1 : Nat) : Real)) <= (n : Real) := by
    exact_mod_cast Nat.sub_le n 1
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : Real => fourFiveLogLogLebesgueDensity x *
      (fourFiveMovingFaceKernel A y u c n -
        fourFiveRealMovingFaceKernel A y u c x))
    (C := fourFiveLogLogCellMeshBound A *
      fourFiveMovingFaceCellOscillationEnvelope A Y y u c n)
    (a := ((n - 1 : Nat) : Real)) (b := (n : Real)) (fun x hx => by
      rw [Real.norm_eq_abs, abs_mul]
      have hxIoc : x ∈ Set.Ioc (((n - 1 : Nat) : Real)) (n : Real) := by
        simpa only [Set.uIoc_of_le hab] using hx
      have hxIcc : x ∈ Set.Icc (((n - 1 : Nat) : Real)) (n : Real) := by
        simpa only [Set.uIcc_of_le hab] using Set.uIoc_subset_uIcc hx
      have hdensity := fourFiveLogLogLebesgueDensity_le_meshBound hA
        (Finset.mem_Ioc.mp hn).1 hxIcc
      have hkernel := abs_fourFiveMovingFaceKernel_nat_sub_real_le_envelope
        (u := u) (c := c) hy hyA hn hxIoc
      rw [abs_of_nonneg hdensity.1]
      exact mul_le_mul hdensity.2 hkernel (abs_nonneg _)
        (fourFiveLogLogCellMeshBound_pos hA).le)
  have hnOne : 1 <= n := by
    have := (Finset.mem_Ioc.mp hn).1
    omega
  have hcellLength :
      |(n : Real) - ((n - 1 : Nat) : Real)| = 1 := by
    rw [Nat.cast_sub hnOne, Nat.cast_one]
    have hnCast : (1 : Real) <= (n : Real) := by
      exact_mod_cast hnOne
    rw [abs_of_nonneg (by linarith)]
    ring
  simpa only [fourFiveMovingFaceLebesgueCellDefect,
    Real.norm_eq_abs, hcellLength, mul_one] using hnorm

















theorem fourFiveMovingFaceRightEndpointCellSum_sub_real_eq_defectSum
    {A Y y : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    fourFiveMovingFaceRightEndpointCellSum A Y y u c -
        fourFiveMovingFaceRealCellIntegralSum A Y y u c =
      fourFiveMovingFaceLebesgueCellDefectSum A Y y u c := by
  unfold fourFiveMovingFaceRightEndpointCellSum
    fourFiveMovingFaceRealCellIntegralSum
    fourFiveMovingFaceLebesgueCellDefectSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  exact fourFiveLebesgueCell_sample_sub_real_eq_defect hy hyA hn

/-- Finite one-dimensional log-log-cell quadrature.  The factor `2` is the
one unit of telescoping interior variation plus the one possible strict-face
cell. -/
theorem abs_fourFiveMovingFaceLebesgueCellDefectSum_le
    {A Y y : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y) :
    |fourFiveMovingFaceLebesgueCellDefectSum A Y y u c| <=
      2 * fourFiveLogLogCellMeshBound A := by
  have hdelta0 : 0 <= fourFiveLogLogCellMeshBound A :=
    (fourFiveLogLogCellMeshBound_pos (hy.trans hyA)).le
  calc
    |fourFiveMovingFaceLebesgueCellDefectSum A Y y u c| <=
        ∑ n ∈ Finset.Ioc A Y,
          |fourFiveMovingFaceLebesgueCellDefect A Y y u c n| := by
      unfold fourFiveMovingFaceLebesgueCellDefectSum
      exact Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ n ∈ Finset.Ioc A Y,
        fourFiveLogLogCellMeshBound A *
          fourFiveMovingFaceCellOscillationEnvelope A Y y u c n := by
      apply Finset.sum_le_sum
      intro n hn
      exact abs_fourFiveMovingFaceLebesgueCellDefect_le
        (u := u) (c := c) hy hyA hn
    _ = fourFiveLogLogCellMeshBound A *
        (∑ n ∈ Finset.Ioc A Y,
          fourFiveMovingFaceCellOscillationEnvelope A Y y u c n) := by
      rw [Finset.mul_sum]
    _ <= fourFiveLogLogCellMeshBound A * 2 := by
      exact mul_le_mul_of_nonneg_left
        (sum_fourFiveMovingFaceCellOscillationEnvelope_le_two
          hy hyA hAY) hdelta0
    _ = 2 * fourFiveLogLogCellMeshBound A := by ring

/-- Final one-dimensional Riemann estimate on the paper's actual cells. -/
theorem abs_fourFiveMovingFaceRightEndpointCellSum_sub_real_le
    {A Y y : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y) :
    |fourFiveMovingFaceRightEndpointCellSum A Y y u c -
        fourFiveMovingFaceRealCellIntegralSum A Y y u c| <=
      2 * fourFiveLogLogCellMeshBound A := by
  rw [fourFiveMovingFaceRightEndpointCellSum_sub_real_eq_defectSum hy hyA]
  exact abs_fourFiveMovingFaceLebesgueCellDefectSum_le hy hyA hAY

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveMovingSimplexCellTelescope -/
section


/-!
# Product telescope for moving-simplex log-log cells

The one-dimensional cell defect has two exact pieces: an interior
telescoping defect and the defect of the unique crossed strict-face cell.
This file carries each piece separately through the two- and
three-coordinate product telescope.

For an arbitrary conditional defect `D(c)` bounded by `R`, the two
replacement positions cost `2 M R` and the three replacement positions
cost `3 M^2 R`, where `M` bounds the total log-log cell mass.  Applying this
once with the interior defect (`R = delta_A`) and once with the strict-face
defect (`R = delta_A`) gives

* one coordinate: `delta_A + delta_A = 2 delta_A`;
* two coordinates: `2 delta_A M + 2 delta_A M = 4 delta_A M`;
* three coordinates: `3 delta_A M^2 + 3 delta_A M^2 = 6 delta_A M^2`.

Every expression is a finite sum of the paper's literal cells.  In
particular, no convergence or abstract mesh hypothesis is used.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## The existing compact mass budget, in literal-cell form -/





/-! ## Generic finite cell-product ledgers -/







theorem abs_fourFiveLogLogCellTelescopeTwo_le
    {D : Real -> Real} {A Y y : Nat} {M R : Real}
    (hA : 2 <= A) (hAY : A <= Y) (hR : 0 <= R)
    (hmass : (∑ n ∈ Finset.Ioc A Y,
      |fourFiveLogLogLebesgueCellAtom n|) <= M)
    (hD : ∀ c : Real, |D c| <= R) :
    |fourFiveLogLogCellTelescopeTwo D A Y y| <= 2 * M * R := by
  have hmass' : (∑ n ∈ Finset.Ioc A Y,
      fourFiveLogLogLebesgueCellAtom n) <= M := by
    rw [← sum_abs_fourFiveLogLogLebesgueCellAtom_eq_sum hA]
    exact hmass
  have hM : 0 <= M := by
    exact (Finset.sum_nonneg fun n _hn =>
      abs_nonneg (fourFiveLogLogLebesgueCellAtom n)).trans hmass
  have hsample :
      |∑ q ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom q *
            D (fourFiveLogCoordinate y q)| <= M * R := by
    exact abs_fourFiveFiniteWeightedSum_le_mass_mul
      (Finset.Ioc A Y) fourFiveLogLogLebesgueCellAtom
      (fun q => D (fourFiveLogCoordinate y q))
      hmass (fun q _hq => hD _) hR
  have hintegrated :
      |∑ p ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              D (fourFiveRealLogCoordinate y x)| <= M * R := by
    exact abs_sum_fourFiveLogLogWeightedCellIntegrals_le_mass_mul
      hA hAY hR hmass' (fun _p _hp x _hx => hD _)
  unfold fourFiveLogLogCellTelescopeTwo
  calc
    |(∑ q ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom q *
            D (fourFiveLogCoordinate y q)) +
        ∑ p ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              D (fourFiveRealLogCoordinate y x)| <=
      |∑ q ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom q *
            D (fourFiveLogCoordinate y q)| +
        |∑ p ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              D (fourFiveRealLogCoordinate y x)| := abs_add_le _ _
    _ <= M * R + M * R := add_le_add hsample hintegrated
    _ = 2 * M * R := by ring



theorem abs_fourFiveLogLogCellTelescopeThreeRightOrdered_le
    {D : Real -> Real} {A Y y : Nat} {M R : Real}
    (hA : 2 <= A) (hAY : A <= Y) (hR : 0 <= R)
    (hmass : (∑ n ∈ Finset.Ioc A Y,
      |fourFiveLogLogLebesgueCellAtom n|) <= M)
    (hD : ∀ c : Real, |D c| <= R) :
    |fourFiveLogLogCellTelescopeThreeRightOrdered D A Y y| <=
      3 * M ^ 2 * R := by
  have hmass' : (∑ n ∈ Finset.Ioc A Y,
      fourFiveLogLogLebesgueCellAtom n) <= M := by
    rw [← sum_abs_fourFiveLogLogLebesgueCellAtom_eq_sum hA]
    exact hmass
  have hM : 0 <= M := by
    exact (Finset.sum_nonneg fun n _hn =>
      abs_nonneg (fourFiveLogLogLebesgueCellAtom n)).trans hmass
  have hMR : 0 <= M * R := mul_nonneg hM hR
  have htwo (r : Nat) :
      |fourFiveLogLogCellTelescopeTwo
        (fun c => D (c + fourFiveLogCoordinate y r)) A Y y| <=
          2 * M * R := by
    exact abs_fourFiveLogLogCellTelescopeTwo_le hA hAY hR hmass
      (fun c => hD _)
  have hfirst :
      |∑ r ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom r *
            fourFiveLogLogCellTelescopeTwo
              (fun c => D (c + fourFiveLogCoordinate y r)) A Y y| <=
        M * (2 * M * R) := by
    exact abs_fourFiveFiniteWeightedSum_le_mass_mul
      (Finset.Ioc A Y) fourFiveLogLogLebesgueCellAtom
      (fun r => fourFiveLogLogCellTelescopeTwo
        (fun c => D (c + fourFiveLogCoordinate y r)) A Y y)
      hmass (fun r _hr => htwo r)
      (by positivity)
  have hinner (x : Real) :
      |∑ q ∈ Finset.Ioc A Y,
          ∫ z in (((q - 1 : Nat) : Real))..(q : Real),
            fourFiveLogLogLebesgueDensity z *
              D (fourFiveRealLogCoordinate y x +
                fourFiveRealLogCoordinate y z)| <= M * R := by
    exact abs_sum_fourFiveLogLogWeightedCellIntegrals_le_mass_mul
      hA hAY hR hmass' (fun _q _hq z _hz => hD _)
  have hthird :
      |∑ p ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              (∑ q ∈ Finset.Ioc A Y,
                ∫ z in (((q - 1 : Nat) : Real))..(q : Real),
                  fourFiveLogLogLebesgueDensity z *
                    D (fourFiveRealLogCoordinate y x +
                      fourFiveRealLogCoordinate y z))| <= M * (M * R) := by
    exact abs_sum_fourFiveLogLogWeightedCellIntegrals_le_mass_mul
      hA hAY hMR hmass' (fun _p _hp x _hx => hinner x)
  unfold fourFiveLogLogCellTelescopeThreeRightOrdered
  calc
    |(∑ r ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom r *
            fourFiveLogLogCellTelescopeTwo
              (fun c => D (c + fourFiveLogCoordinate y r)) A Y y) +
        ∑ p ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              (∑ q ∈ Finset.Ioc A Y,
                ∫ z in (((q - 1 : Nat) : Real))..(q : Real),
                  fourFiveLogLogLebesgueDensity z *
                    D (fourFiveRealLogCoordinate y x +
                      fourFiveRealLogCoordinate y z))| <=
      |∑ r ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom r *
            fourFiveLogLogCellTelescopeTwo
              (fun c => D (c + fourFiveLogCoordinate y r)) A Y y| +
        |∑ p ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              (∑ q ∈ Finset.Ioc A Y,
                ∫ z in (((q - 1 : Nat) : Real))..(q : Real),
                  fourFiveLogLogLebesgueDensity z *
                    D (fourFiveRealLogCoordinate y x +
                      fourFiveRealLogCoordinate y z))| := abs_add_le _ _
    _ <= M * (2 * M * R) + M * (M * R) := add_le_add hfirst hthird
    _ = 3 * M ^ 2 * R := by ring

/-! ## Interior and strict-face specializations -/





























/-! ## Corollaries with the paper's common compact mass cap -/





end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveMovingSimplexCellIdentification -/
section


/-!
# Exact finite-cell identification for the moving simplex

This file identifies the two-coordinate cell telescope with the literal
difference between the right-corner sampled product and the iterated real
cell integral.  The proof inserts one hybrid product.  All rearrangements
are finite-sum identities or Fubini on one compact cell rectangle; the
joint kernel is measurable and bounded there.

The same real kernel is also prepared in three coordinates.  It is the
literal physical-variable form of the logarithmic moving-simplex density.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## Real moving-simplex kernels -/







theorem fourFiveRealMovingSimplexKernelTwo_eq_face_first
    {A y : Nat} {u x z : Real} (hzA : (A : Real) < z) :
    fourFiveRealMovingSimplexKernelTwo A y u x z =
      fourFiveRealMovingFaceKernel A y u
        (fourFiveRealLogCoordinate y z) x := by
  unfold fourFiveRealMovingSimplexKernelTwo
    fourFiveRealMovingFaceKernel fourFiveRealMovingFaceReciprocal
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveRealMovingSimplexKernelTwo_eq_face_second
    {A y : Nat} {u x z : Real} (hxA : (A : Real) < x) :
    fourFiveRealMovingSimplexKernelTwo A y u x z =
      fourFiveRealMovingFaceKernel A y u
        (fourFiveRealLogCoordinate y x) z := by
  unfold fourFiveRealMovingSimplexKernelTwo
    fourFiveRealMovingFaceKernel fourFiveRealMovingFaceReciprocal
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveRealMovingSimplexKernelTwo_natCast
    {A Y y p q : Nat} {u : Real}
    (_hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y) :
    fourFiveRealMovingSimplexKernelTwo A y u (p : Real) (q : Real) =
      fourFiveMovingSimplexKernelTwo A y u p q := by
  have hqA : (A : Real) < (q : Real) := by
    exact_mod_cast (Finset.mem_Ioc.mp hq).1
  rw [fourFiveRealMovingSimplexKernelTwo_eq_face_first hqA,
    fourFiveRealLogCoordinate_natCast,
    fourFiveRealMovingFaceKernel_natCast,
    ← fourFiveMovingSimplexKernelTwo_eq_face_first hq]

theorem fourFiveRealMovingSimplexKernelTwo_nonneg_le_one
    {A y : Nat} {u x z : Real} :
    0 <= fourFiveRealMovingSimplexKernelTwo A y u x z ∧
      fourFiveRealMovingSimplexKernelTwo A y u x z <= 1 := by
  unfold fourFiveRealMovingSimplexKernelTwo
  split_ifs with h
  · have hden : 1 < u - fourFiveRealLogCoordinate y x -
        fourFiveRealLogCoordinate y z := by
      linarith [h.2.2]
    constructor
    · exact inv_nonneg.mpr (zero_le_one.trans hden.le)
    · simpa only [inv_one] using
        (inv_le_inv₀ (zero_lt_one.trans hden) zero_lt_one).mpr hden.le
  · exact ⟨le_rfl, zero_le_one⟩

theorem measurable_fourFiveRealMovingSimplexKernelTwo
    (A y : Nat) (u : Real) :
    Measurable (Function.uncurry
      (fourFiveRealMovingSimplexKernelTwo A y u)) := by
  have hcoordX : Measurable
      (fun p : Real × Real => fourFiveRealLogCoordinate y p.1) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_fst
  have hcoordZ : Measurable
      (fun p : Real × Real => fourFiveRealLogCoordinate y p.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_snd
  have hactive : MeasurableSet {p : Real × Real |
      (A : Real) < p.1 ∧ (A : Real) < p.2 ∧
        fourFiveRealLogCoordinate y p.1 +
          fourFiveRealLogCoordinate y p.2 < u - 1} :=
    (measurable_fst measurableSet_Ioi).inter
      ((measurable_snd measurableSet_Ioi).inter
        ((hcoordX.add hcoordZ) measurableSet_Iio))
  have hrecip : Measurable (fun p : Real × Real =>
      (u - fourFiveRealLogCoordinate y p.1 -
        fourFiveRealLogCoordinate y p.2)⁻¹) :=
    ((measurable_const.sub hcoordX).sub hcoordZ).inv
  unfold Function.uncurry fourFiveRealMovingSimplexKernelTwo
  exact Measurable.ite hactive hrecip measurable_const



theorem fourFiveRealMovingSimplexKernelThree_eq_two_shift
    {A y : Nat} {u x z w : Real} (hwA : (A : Real) < w) :
    fourFiveRealMovingSimplexKernelThree A y u x z w =
      fourFiveRealMovingSimplexKernelTwo A y
        (u - fourFiveRealLogCoordinate y w) x z := by
  unfold fourFiveRealMovingSimplexKernelThree
    fourFiveRealMovingSimplexKernelTwo
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith



theorem fourFiveMovingSimplexKernelThree_eq_two_shift
    {A Y y p q r : Nat} {u : Real}
    (hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y)
    (hr : r ∈ Finset.Ioc A Y) :
    fourFiveMovingSimplexKernelThree A y u p q r =
      fourFiveMovingSimplexKernelTwo A y
        (u - fourFiveLogCoordinate y r) p q := by
  unfold fourFiveMovingSimplexKernelThree
    fourFiveMovingSimplexKernelTwo
  have hpA := (Finset.mem_Ioc.mp hp).1
  have hqA := (Finset.mem_Ioc.mp hq).1
  have hrA := (Finset.mem_Ioc.mp hr).1
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveRealMovingSimplexKernelThree_natCast
    {A Y y p q r : Nat} {u : Real}
    (hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y)
    (hr : r ∈ Finset.Ioc A Y) :
    fourFiveRealMovingSimplexKernelThree A y u
        (p : Real) (q : Real) (r : Real) =
      fourFiveMovingSimplexKernelThree A y u p q r := by
  have hrA : (A : Real) < (r : Real) := by
    exact_mod_cast (Finset.mem_Ioc.mp hr).1
  rw [fourFiveRealMovingSimplexKernelThree_eq_two_shift hrA,
    fourFiveRealLogCoordinate_natCast,
    fourFiveRealMovingSimplexKernelTwo_natCast hp hq,
    ← fourFiveMovingSimplexKernelThree_eq_two_shift hp hq hr]

theorem fourFiveMovingFaceKernel_shift
    (A y n : Nat) (u c d : Real) :
    fourFiveMovingFaceKernel A y (u - d) c n =
      fourFiveMovingFaceKernel A y u (c + d) n := by
  unfold fourFiveMovingFaceKernel
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveRealMovingFaceKernel_shift
    (A y : Nat) (u c d x : Real) :
    fourFiveRealMovingFaceKernel A y (u - d) c x =
      fourFiveRealMovingFaceKernel A y u (c + d) x := by
  unfold fourFiveRealMovingFaceKernel fourFiveRealMovingFaceReciprocal
  split_ifs <;> simp_all <;> ring_nf at * <;> linarith

theorem fourFiveMovingFaceLebesgueCellDefectSum_shift
    (A Y y : Nat) (u c d : Real) :
    fourFiveMovingFaceLebesgueCellDefectSum A Y y (u - d) c =
      fourFiveMovingFaceLebesgueCellDefectSum A Y y u (c + d) := by
  unfold fourFiveMovingFaceLebesgueCellDefectSum
    fourFiveMovingFaceLebesgueCellDefect
  apply Finset.sum_congr rfl
  intro n _hn
  apply intervalIntegral.integral_congr
  intro x _hx
  exact congrArg
    (fun z : Real => fourFiveLogLogLebesgueDensity x * z)
    (congrArg₂ (fun a b : Real => a - b)
      (fourFiveMovingFaceKernel_shift A y n u c d)
      (fourFiveRealMovingFaceKernel_shift A y u c d x))

/-! ## Integrability on one literal cell rectangle -/



private theorem integrable_fourFiveRealMovingSimplexDensityTwo_cell
    {A Y y p q : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y) :
    let mu := volume.restrict
      (Set.Ioc (((p - 1 : Nat) : Real)) (p : Real))
    let nu := volume.restrict
      (Set.Ioc (((q - 1 : Nat) : Real)) (q : Real))
    Integrable (fourFiveRealMovingSimplexDensityTwo A y u) (mu.prod nu) := by
  dsimp only
  let mu : Measure Real := volume.restrict
    (Set.Ioc (((p - 1 : Nat) : Real)) (p : Real))
  let nu : Measure Real := volume.restrict
    (Set.Ioc (((q - 1 : Nat) : Real)) (q : Real))
  let delta := fourFiveLogLogCellMeshBound A
  have hA : 2 <= A := hy.trans hyA
  have hdelta : 0 <= delta := (fourFiveLogLogCellMeshBound_pos hA).le
  have hmeas : Measurable
      (fourFiveRealMovingSimplexDensityTwo A y u) := by
    unfold fourFiveRealMovingSimplexDensityTwo
    exact ((measurable_fourFiveLogLogLebesgueDensity.comp measurable_fst).mul
      (measurable_fourFiveLogLogLebesgueDensity.comp measurable_snd)).mul
        (measurable_fourFiveRealMovingSimplexKernelTwo A y u)
  have hconst : Integrable (fun _ : Real × Real => delta ^ 2)
      (mu.prod nu) := integrable_const _
  have hbound : ∀ᵐ r ∂(mu.prod nu),
      ‖fourFiveRealMovingSimplexDensityTwo A y u r‖ <= delta ^ 2 := by
    rw [Measure.ae_prod_iff_ae_ae
      (measurableSet_le hmeas.norm measurable_const)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hdx := fourFiveLogLogLebesgueDensity_le_meshBound hA
      (Finset.mem_Ioc.mp hp).1 (Set.Ioc_subset_Icc_self hx)
    have hdz := fourFiveLogLogLebesgueDensity_le_meshBound hA
      (Finset.mem_Ioc.mp hq).1 (Set.Ioc_subset_Icc_self hz)
    have hK := fourFiveRealMovingSimplexKernelTwo_nonneg_le_one
      (A := A) (y := y) (u := u) (x := x) (z := z)
    rw [fourFiveRealMovingSimplexDensityTwo, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg hdx.1, abs_of_nonneg hdz.1,
      abs_of_nonneg hK.1, pow_two]
    exact calc
      fourFiveLogLogLebesgueDensity x *
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo A y u x z <=
        delta * delta * 1 := by
          exact mul_le_mul
            (mul_le_mul hdx.2 hdz.2 hdz.1 hdelta)
            hK.2 hK.1 (mul_nonneg hdelta hdelta)
      _ = delta * delta := mul_one _
  exact hconst.mono' hmeas.aestronglyMeasurable hbound

private theorem intervalIntegrable_fourFiveRealMovingSimplexTwo_partial_cell
    {A Y y p q : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y) :
    IntervalIntegrable
      (fun x : Real => fourFiveLogLogLebesgueDensity x *
        (∫ z in (((q - 1 : Nat) : Real))..(q : Real),
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo A y u x z))
      volume (((p - 1 : Nat) : Real)) (p : Real) := by
  have hporder : (((p - 1 : Nat) : Real)) <= (p : Real) := by
    exact_mod_cast Nat.sub_le p 1
  have hqorder : (((q - 1 : Nat) : Real)) <= (q : Real) := by
    exact_mod_cast Nat.sub_le q 1
  let mu : Measure Real := volume.restrict
    (Set.Ioc (((p - 1 : Nat) : Real)) (p : Real))
  let nu : Measure Real := volume.restrict
    (Set.Ioc (((q - 1 : Nat) : Real)) (q : Real))
  have hjoint := integrable_fourFiveRealMovingSimplexDensityTwo_cell
    (u := u) hy hyA hp hq
  have hpartial := hjoint.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hporder]
  simpa [mu, nu, intervalIntegral.integral_of_le hqorder,
    fourFiveRealMovingSimplexDensityTwo,
    MeasureTheory.integral_const_mul, mul_assoc] using hpartial

/-! ## Sample, hybrid, and fully integrated two-coordinate products -/







theorem fourFiveMovingSimplexRightEndpointProductTwo_sub_hybrid
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    fourFiveMovingSimplexRightEndpointProductTwo A Y y u -
        fourFiveMovingSimplexHybridCellProductTwo A Y y u =
      ∑ q ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom q *
          fourFiveMovingFaceLebesgueCellDefectSum A Y y u
            (fourFiveLogCoordinate y q) := by
  unfold fourFiveMovingSimplexRightEndpointProductTwo
    fourFiveLebesgueCellProductTwo fourFiveFiniteProductTwo
    fourFiveMovingSimplexHybridCellProductTwo
  calc
    (∑ p ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom p *
          (∑ q ∈ Finset.Ioc A Y,
            fourFiveLogLogLebesgueCellAtom q *
              fourFiveMovingSimplexKernelTwo A y u p q)) -
        ∑ p ∈ Finset.Ioc A Y,
          ∑ q ∈ Finset.Ioc A Y,
            fourFiveLogLogLebesgueCellAtom q *
              (∫ x in (((p - 1 : Nat) : Real))..(p : Real),
                fourFiveLogLogLebesgueDensity x *
                  fourFiveRealMovingSimplexKernelTwo A y u x (q : Real)) =
      ∑ p ∈ Finset.Ioc A Y,
        ∑ q ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom q *
            (fourFiveLogLogLebesgueCellAtom p *
                fourFiveMovingSimplexKernelTwo A y u p q -
              ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
                fourFiveLogLogLebesgueDensity x *
                  fourFiveRealMovingSimplexKernelTwo A y u x (q : Real)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _hp
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro q _hq
        ring
    _ = ∑ q ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom q *
          (∑ p ∈ Finset.Ioc A Y,
            (fourFiveLogLogLebesgueCellAtom p *
                fourFiveMovingSimplexKernelTwo A y u p q -
              ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
                fourFiveLogLogLebesgueDensity x *
                  fourFiveRealMovingSimplexKernelTwo A y u x (q : Real))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _hq
      rw [Finset.mul_sum]
    _ = ∑ q ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom q *
          fourFiveMovingFaceLebesgueCellDefectSum A Y y u
            (fourFiveLogCoordinate y q) := by
      apply Finset.sum_congr rfl
      intro q hq
      apply congrArg (fun z : Real => fourFiveLogLogLebesgueCellAtom q * z)
      unfold fourFiveMovingFaceLebesgueCellDefectSum
      apply Finset.sum_congr rfl
      intro p hp
      rw [fourFiveMovingSimplexKernelTwo_eq_face_first hq]
      have hqA : (A : Real) < (q : Real) := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).1
      have hreal (x : Real) :
          fourFiveRealMovingSimplexKernelTwo A y u x (q : Real) =
            fourFiveRealMovingFaceKernel A y u
              (fourFiveLogCoordinate y q) x := by
        simpa only [fourFiveRealLogCoordinate_natCast] using
          (fourFiveRealMovingSimplexKernelTwo_eq_face_first
            (A := A) (y := y) (u := u) (x := x)
            (z := (q : Real)) hqA)
      have hintegral :
          (∫ x in (((p - 1 : Nat) : Real))..(p : Real),
              fourFiveLogLogLebesgueDensity x *
                fourFiveRealMovingSimplexKernelTwo A y u x (q : Real)) =
            ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
              fourFiveLogLogLebesgueDensity x *
                fourFiveRealMovingFaceKernel A y u
                  (fourFiveLogCoordinate y q) x := by
        apply intervalIntegral.integral_congr
        intro x _hx
        exact congrArg (fun t : Real =>
          fourFiveLogLogLebesgueDensity x * t) (hreal x)
      rw [hintegral]
      exact fourFiveLebesgueCell_sample_sub_real_eq_defect hy hyA hp



/-- Exact two-coordinate finite-cell telescope. -/
theorem fourFiveMovingSimplexRightEndpointProductTwo_sub_iterated_eq_telescope
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    fourFiveMovingSimplexRightEndpointProductTwo A Y y u -
        fourFiveMovingSimplexIteratedRealCellProductTwo A Y y u =
      fourFiveLogLogCellTelescopeTwo
        (fourFiveMovingFaceLebesgueCellDefectSum A Y y u) A Y y := by
  rw [show fourFiveMovingSimplexRightEndpointProductTwo A Y y u -
      fourFiveMovingSimplexIteratedRealCellProductTwo A Y y u =
      (fourFiveMovingSimplexRightEndpointProductTwo A Y y u -
        fourFiveMovingSimplexHybridCellProductTwo A Y y u) +
      (fourFiveMovingSimplexHybridCellProductTwo A Y y u -
        fourFiveMovingSimplexIteratedRealCellProductTwo A Y y u) by ring,
    fourFiveMovingSimplexRightEndpointProductTwo_sub_hybrid hy hyA,
    fourFiveMovingSimplexHybridCellProductTwo_sub_iterated hy hyA]
  rfl

/-- Quantitative two-coordinate consequence of the exact telescope.  Its
`4 delta_A M` is the sum of the separately established interior and
strict-face budgets `2 delta_A M + 2 delta_A M`. -/
theorem abs_fourFiveMovingSimplexRightEndpointProductTwo_sub_iterated_le
    {A Y y : Nat} {u M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y)
    (hmass : (∑ n ∈ Finset.Ioc A Y,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    |fourFiveMovingSimplexRightEndpointProductTwo A Y y u -
        fourFiveMovingSimplexIteratedRealCellProductTwo A Y y u| <=
      4 * fourFiveLogLogCellMeshBound A * M := by
  rw [fourFiveMovingSimplexRightEndpointProductTwo_sub_iterated_eq_telescope
    hy hyA]
  have h := abs_fourFiveLogLogCellTelescopeTwo_le
    (D := fourFiveMovingFaceLebesgueCellDefectSum A Y y u)
    (A := A) (Y := Y) (y := y)
    (M := M) (R := 2 * fourFiveLogLogCellMeshBound A)
    (hy.trans hyA) hAY
    (mul_nonneg (by norm_num)
      (fourFiveLogLogCellMeshBound_pos (hy.trans hyA)).le)
    hmass (fun c =>
      abs_fourFiveMovingFaceLebesgueCellDefectSum_le hy hyA hAY)
  convert h using 1; ring

/-! ## Three coordinates, using the exact two-coordinate block -/







theorem fourFiveMovingSimplexRightEndpointProductThree_eq_sum_two
    {A Y y : Nat} {u : Real} :
    fourFiveMovingSimplexRightEndpointProductThree A Y y u =
      ∑ r ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom r *
          fourFiveMovingSimplexRightEndpointProductTwo A Y y
            (u - fourFiveLogCoordinate y r) := by
  unfold fourFiveMovingSimplexRightEndpointProductThree
    fourFiveLebesgueCellProductThree fourFiveFiniteProductThree
    fourFiveMovingSimplexRightEndpointProductTwo
    fourFiveLebesgueCellProductTwo fourFiveFiniteProductTwo
  simp_rw [Finset.mul_sum]
  calc
    (∑ p ∈ Finset.Ioc A Y,
      ∑ q ∈ Finset.Ioc A Y,
        ∑ r ∈ Finset.Ioc A Y,
          fourFiveLogLogLebesgueCellAtom p *
            (fourFiveLogLogLebesgueCellAtom q *
              (fourFiveLogLogLebesgueCellAtom r *
                fourFiveMovingSimplexKernelThree A y u p q r))) =
      ∑ p ∈ Finset.Ioc A Y,
        ∑ r ∈ Finset.Ioc A Y,
          ∑ q ∈ Finset.Ioc A Y,
            fourFiveLogLogLebesgueCellAtom p *
              (fourFiveLogLogLebesgueCellAtom q *
                (fourFiveLogLogLebesgueCellAtom r *
                  fourFiveMovingSimplexKernelThree A y u p q r)) := by
      apply Finset.sum_congr rfl
      intro p _hp
      rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.Ioc A Y,
        ∑ p ∈ Finset.Ioc A Y,
          ∑ q ∈ Finset.Ioc A Y,
            fourFiveLogLogLebesgueCellAtom p *
              (fourFiveLogLogLebesgueCellAtom q *
                (fourFiveLogLogLebesgueCellAtom r *
                  fourFiveMovingSimplexKernelThree A y u p q r)) := by
      rw [Finset.sum_comm]
    _ = ∑ r ∈ Finset.Ioc A Y,
        ∑ p ∈ Finset.Ioc A Y,
          ∑ q ∈ Finset.Ioc A Y,
            fourFiveLogLogLebesgueCellAtom r *
              (fourFiveLogLogLebesgueCellAtom p *
                (fourFiveLogLogLebesgueCellAtom q *
                  fourFiveMovingSimplexKernelTwo A y
                    (u - fourFiveLogCoordinate y r) p q)) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [fourFiveMovingSimplexKernelThree_eq_two_shift hp hq hr]
      ring

theorem fourFiveMovingSimplexRightEndpointProductThree_sub_twoIntegrated
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    fourFiveMovingSimplexRightEndpointProductThree A Y y u -
        fourFiveMovingSimplexTwoIntegratedHybridThree A Y y u =
      ∑ r ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueCellAtom r *
          fourFiveLogLogCellTelescopeTwo
            (fun c => fourFiveMovingFaceLebesgueCellDefectSum A Y y u
              (c + fourFiveLogCoordinate y r)) A Y y := by
  rw [fourFiveMovingSimplexRightEndpointProductThree_eq_sum_two]
  unfold fourFiveMovingSimplexTwoIntegratedHybridThree
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← mul_sub]
  rw [fourFiveMovingSimplexRightEndpointProductTwo_sub_iterated_eq_telescope
    hy hyA]
  apply congrArg (fun z : Real => fourFiveLogLogLebesgueCellAtom r * z)
  apply congrArg
    (fun D : Real -> Real => fourFiveLogLogCellTelescopeTwo D A Y y)
  funext c
  exact fourFiveMovingFaceLebesgueCellDefectSum_shift A Y y u c
    (fourFiveLogCoordinate y r)

theorem fourFiveRealMovingSimplexKernelThree_nonneg_le_one
    {A y : Nat} {u x z w : Real} :
    0 <= fourFiveRealMovingSimplexKernelThree A y u x z w ∧
      fourFiveRealMovingSimplexKernelThree A y u x z w <= 1 := by
  unfold fourFiveRealMovingSimplexKernelThree
  split_ifs with h
  · have hden : 1 < u - fourFiveRealLogCoordinate y x -
        fourFiveRealLogCoordinate y z - fourFiveRealLogCoordinate y w := by
      linarith [h.2.2.2]
    constructor
    · exact inv_nonneg.mpr (zero_le_one.trans hden.le)
    · simpa only [inv_one] using
        (inv_le_inv₀ (zero_lt_one.trans hden) zero_lt_one).mpr hden.le
  · exact ⟨le_rfl, zero_le_one⟩

theorem measurable_fourFiveRealMovingSimplexKernelThree
    (A y : Nat) (u : Real) :
    Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealMovingSimplexKernelThree A y u p.1.1 p.1.2 p.2) := by
  have hx : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealLogCoordinate y p.1.1) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_fst.comp measurable_fst)
  have hz : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealLogCoordinate y p.1.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealLogCoordinate y p.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_snd
  have hactive : MeasurableSet {p : (Real × Real) × Real |
      (A : Real) < p.1.1 ∧ (A : Real) < p.1.2 ∧
        (A : Real) < p.2 ∧
        fourFiveRealLogCoordinate y p.1.1 +
          fourFiveRealLogCoordinate y p.1.2 +
            fourFiveRealLogCoordinate y p.2 < u - 1} :=
    ((measurable_fst.comp measurable_fst) measurableSet_Ioi).inter
      (((measurable_snd.comp measurable_fst) measurableSet_Ioi).inter
        ((measurable_snd measurableSet_Ioi).inter
          (((hx.add hz).add hw) measurableSet_Iio)))
  have hrecip : Measurable (fun p : (Real × Real) × Real =>
      (u - fourFiveRealLogCoordinate y p.1.1 -
        fourFiveRealLogCoordinate y p.1.2 -
          fourFiveRealLogCoordinate y p.2)⁻¹) :=
    (((measurable_const.sub hx).sub hz).sub hw).inv
  unfold fourFiveRealMovingSimplexKernelThree
  exact Measurable.ite hactive hrecip measurable_const



private theorem integrable_fourFiveRealMovingSimplexDensityThree_cell
    {A Y y p q r : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A)
    (hp : p ∈ Finset.Ioc A Y) (hq : q ∈ Finset.Ioc A Y)
    (hr : r ∈ Finset.Ioc A Y) :
    let mu := volume.restrict
      (Set.Ioc (((p - 1 : Nat) : Real)) (p : Real))
    let nu := volume.restrict
      (Set.Ioc (((q - 1 : Nat) : Real)) (q : Real))
    let xi := volume.restrict
      (Set.Ioc (((r - 1 : Nat) : Real)) (r : Real))
    Integrable (fourFiveRealMovingSimplexDensityThree A y u)
      ((mu.prod nu).prod xi) := by
  dsimp only
  let mu : Measure Real := volume.restrict
    (Set.Ioc (((p - 1 : Nat) : Real)) (p : Real))
  let nu : Measure Real := volume.restrict
    (Set.Ioc (((q - 1 : Nat) : Real)) (q : Real))
  let xi : Measure Real := volume.restrict
    (Set.Ioc (((r - 1 : Nat) : Real)) (r : Real))
  let delta := fourFiveLogLogCellMeshBound A
  have hA : 2 <= A := hy.trans hyA
  have hdelta : 0 <= delta := (fourFiveLogLogCellMeshBound_pos hA).le
  have hmeas : Measurable
      (fourFiveRealMovingSimplexDensityThree A y u) := by
    unfold fourFiveRealMovingSimplexDensityThree
    exact (((measurable_fourFiveLogLogLebesgueDensity.comp
      (measurable_fst.comp measurable_fst)).mul
        (measurable_fourFiveLogLogLebesgueDensity.comp
          (measurable_snd.comp measurable_fst))).mul
            (measurable_fourFiveLogLogLebesgueDensity.comp measurable_snd)).mul
      (measurable_fourFiveRealMovingSimplexKernelThree A y u)
  have hconst : Integrable
      (fun _ : (Real × Real) × Real => delta ^ 3)
      ((mu.prod nu).prod xi) := integrable_const _
  have hbound : ∀ᵐ s ∂((mu.prod nu).prod xi),
      ‖fourFiveRealMovingSimplexDensityThree A y u s‖ <= delta ^ 3 := by
    simp only [mu, nu, xi, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)]
      with s hs
    rcases s with ⟨⟨x, z⟩, w⟩
    rcases hs with ⟨⟨hx, hz⟩, hw⟩
    have hdx := fourFiveLogLogLebesgueDensity_le_meshBound hA
      (Finset.mem_Ioc.mp hp).1 (Set.Ioc_subset_Icc_self hx)
    have hdz := fourFiveLogLogLebesgueDensity_le_meshBound hA
      (Finset.mem_Ioc.mp hq).1 (Set.Ioc_subset_Icc_self hz)
    have hdw := fourFiveLogLogLebesgueDensity_le_meshBound hA
      (Finset.mem_Ioc.mp hr).1 (Set.Ioc_subset_Icc_self hw)
    have hK := fourFiveRealMovingSimplexKernelThree_nonneg_le_one
      (A := A) (y := y) (u := u) (x := x) (z := z) (w := w)
    rw [fourFiveRealMovingSimplexDensityThree, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg hdx.1,
      abs_of_nonneg hdz.1, abs_of_nonneg hdw.1,
      abs_of_nonneg hK.1, pow_succ, pow_two]
    have hxyz :
        fourFiveLogLogLebesgueDensity x *
            fourFiveLogLogLebesgueDensity z *
              fourFiveLogLogLebesgueDensity w <=
          delta * delta * delta :=
      mul_le_mul
        (mul_le_mul hdx.2 hdz.2 hdz.1 hdelta)
        hdw.2 hdw.1 (mul_nonneg hdelta hdelta)
    have hall :
        fourFiveLogLogLebesgueDensity x *
              fourFiveLogLogLebesgueDensity z *
                fourFiveLogLogLebesgueDensity w *
            fourFiveRealMovingSimplexKernelThree A y u x z w <=
          (delta * delta * delta) * 1 :=
      mul_le_mul hxyz hK.2 hK.1
        (mul_nonneg (mul_nonneg hdelta hdelta) hdelta)
    simpa only [mul_one] using hall
  exact hconst.mono' hmeas.aestronglyMeasurable hbound





























/-- Exact three-coordinate finite-cell telescope in the order naturally
produced by the final-coordinate hybrid. -/
theorem fourFiveMovingSimplexRightEndpointProductThree_sub_iterated_eq_telescope
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    fourFiveMovingSimplexRightEndpointProductThree A Y y u -
        fourFiveMovingSimplexIteratedRealCellProductThree A Y y u =
      fourFiveLogLogCellTelescopeThreeRightOrdered
        (fourFiveMovingFaceLebesgueCellDefectSum A Y y u) A Y y := by
  rw [show fourFiveMovingSimplexRightEndpointProductThree A Y y u -
      fourFiveMovingSimplexIteratedRealCellProductThree A Y y u =
      (fourFiveMovingSimplexRightEndpointProductThree A Y y u -
        fourFiveMovingSimplexTwoIntegratedHybridThree A Y y u) +
      (fourFiveMovingSimplexTwoIntegratedHybridThree A Y y u -
        fourFiveMovingSimplexIteratedRealCellProductThree A Y y u) by ring,
    fourFiveMovingSimplexRightEndpointProductThree_sub_twoIntegrated hy hyA,
    fourFiveMovingSimplexTwoIntegratedHybridThree_sub_iterated hy hyA]
  rfl

/-- Quantitative three-coordinate consequence of the exact hybrid identity.
The constant is the preserved split budget
`3 delta_A M^2 + 3 delta_A M^2 = 6 delta_A M^2`. -/
theorem abs_fourFiveMovingSimplexRightEndpointProductThree_sub_iterated_le
    {A Y y : Nat} {u M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y)
    (hmass : (∑ n ∈ Finset.Ioc A Y,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    |fourFiveMovingSimplexRightEndpointProductThree A Y y u -
        fourFiveMovingSimplexIteratedRealCellProductThree A Y y u| <=
      6 * fourFiveLogLogCellMeshBound A * M ^ 2 := by
  rw [fourFiveMovingSimplexRightEndpointProductThree_sub_iterated_eq_telescope
    hy hyA]
  have h := abs_fourFiveLogLogCellTelescopeThreeRightOrdered_le
    (D := fourFiveMovingFaceLebesgueCellDefectSum A Y y u)
    (A := A) (Y := Y) (y := y)
    (M := M) (R := 2 * fourFiveLogLogCellMeshBound A)
    (hy.trans hyA) hAY
    (mul_nonneg (by norm_num)
      (fourFiveLogLogCellMeshBound_pos (hy.trans hyA)).le)
    hmass (fun c =>
      abs_fourFiveMovingFaceLebesgueCellDefectSum_le hy hyA hAY)
  exact h.trans_eq (by ring)

/-! ## Exact union of the active physical cells -/

private theorem sum_fourFiveUnitCellIntegrals_eq_interval
    {A Y : Nat} {f : Real -> Real} (hAY : A <= Y)
    (hint : ∀ n ∈ Finset.Ioc A Y,
      IntervalIntegrable f volume
        (((n - 1 : Nat) : Real)) (n : Real)) :
    (∑ n ∈ Finset.Ioc A Y,
        ∫ x in (((n - 1 : Nat) : Real))..(n : Real), f x) =
      ∫ x in (A : Real)..(Y : Real), f x := by
  rw [Erdos390.Full.FriableAsymptotic.sum_Ioc_shift]
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := f) (μ := volume) (a := fun k : Nat => (k : Real)) hAY
    (fun k hk => by
      have hn : k + 1 ∈ Finset.Ioc A Y := by
        simpa [Finset.mem_Ico, Finset.mem_Ioc] using hk
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
        hint (k + 1) hn)
  simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using h

/-- The finite union of one-dimensional paper cells is the single physical
interval `(A,Y]`; this is an exact adjacent-interval identity. -/
theorem fourFiveMovingFaceRealCellIntegralSum_eq_interval
    {A Y y : Nat} {u c : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y) :
    fourFiveMovingFaceRealCellIntegralSum A Y y u c =
      ∫ x in (A : Real)..(Y : Real),
        fourFiveLogLogLebesgueDensity x *
          fourFiveRealMovingFaceKernel A y u c x := by
  unfold fourFiveMovingFaceRealCellIntegralSum
  exact sum_fourFiveUnitCellIntegrals_eq_interval hAY
    (fun n hn => intervalIntegrable_fourFiveDensity_mul_realMovingFace_cell
      hy hyA hn)





private theorem fourFiveTwo_inner_cell_union
    {A Y y p : Nat} {u x : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y)
    (hp : p ∈ Finset.Ioc A Y)
    (hx : x ∈ Set.uIoc (((p - 1 : Nat) : Real)) (p : Real)) :
    (∑ q ∈ Finset.Ioc A Y,
        ∫ z in (((q - 1 : Nat) : Real))..(q : Real),
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo A y u x z) =
      ∫ z in (A : Real)..(Y : Real),
        fourFiveLogLogLebesgueDensity z *
          fourFiveRealMovingSimplexKernelTwo A y u x z := by
  have hporder : (((p - 1 : Nat) : Real)) <= (p : Real) := by
    exact_mod_cast Nat.sub_le p 1
  have hxIoc : x ∈ Set.Ioc (((p - 1 : Nat) : Real)) (p : Real) := by
    simpa [Set.uIoc_of_le hporder] using hx
  have hApred : A <= p - 1 := by
    have := (Finset.mem_Ioc.mp hp).1
    omega
  have hxA : (A : Real) < x :=
    (by exact_mod_cast hApred :
      (A : Real) <= ((p - 1 : Nat) : Real)).trans_lt hxIoc.1
  apply sum_fourFiveUnitCellIntegrals_eq_interval hAY
  intro q hq
  have hface := intervalIntegrable_fourFiveDensity_mul_realMovingFace_cell
    (u := u) (c := fourFiveRealLogCoordinate y x) hy hyA hq
  apply hface.congr
  intro z _hz
  exact congrArg (fun v : Real => fourFiveLogLogLebesgueDensity z * v)
    (fourFiveRealMovingSimplexKernelTwo_eq_face_second
      (A := A) (y := y) (u := u) (x := x) (z := z) hxA).symm

private theorem intervalIntegrable_fourFiveTwo_active_union_cell
    {A Y y p : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y)
    (hp : p ∈ Finset.Ioc A Y) :
    IntervalIntegrable
      (fun x : Real => fourFiveLogLogLebesgueDensity x *
        (∫ z in (A : Real)..(Y : Real),
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo A y u x z))
      volume (((p - 1 : Nat) : Real)) (p : Real) := by
  have hsum : IntervalIntegrable
      (∑ q ∈ Finset.Ioc A Y,
        fun x : Real => fourFiveLogLogLebesgueDensity x *
          (∫ z in (((q - 1 : Nat) : Real))..(q : Real),
            fourFiveLogLogLebesgueDensity z *
              fourFiveRealMovingSimplexKernelTwo A y u x z))
      volume (((p - 1 : Nat) : Real)) (p : Real) :=
    IntervalIntegrable.sum (Finset.Ioc A Y)
      (fun q hq =>
        intervalIntegrable_fourFiveRealMovingSimplexTwo_partial_cell
          (u := u) hy hyA hp hq)
  apply hsum.congr
  intro x hx
  rw [Finset.sum_apply]
  calc
    (∑ q ∈ Finset.Ioc A Y,
        fourFiveLogLogLebesgueDensity x *
          (∫ z in (((q - 1 : Nat) : Real))..(q : Real),
            fourFiveLogLogLebesgueDensity z *
              fourFiveRealMovingSimplexKernelTwo A y u x z)) =
      fourFiveLogLogLebesgueDensity x *
        (∑ q ∈ Finset.Ioc A Y,
          ∫ z in (((q - 1 : Nat) : Real))..(q : Real),
            fourFiveLogLogLebesgueDensity z *
              fourFiveRealMovingSimplexKernelTwo A y u x z) := by
        rw [Finset.mul_sum]
    _ = fourFiveLogLogLebesgueDensity x *
        (∫ z in (A : Real)..(Y : Real),
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo A y u x z) :=
      congrArg (fun v : Real => fourFiveLogLogLebesgueDensity x * v)
        (fourFiveTwo_inner_cell_union (u := u) hy hyA hAY hp hx)

/-- Exact two-dimensional adjacent-cell union. -/
theorem fourFiveMovingSimplexIteratedRealCellProductTwo_eq_activePhysical
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAY : A <= Y) :
    fourFiveMovingSimplexIteratedRealCellProductTwo A Y y u =
      fourFiveMovingSimplexActivePhysicalIntegralTwo A Y y u := by
  unfold fourFiveMovingSimplexIteratedRealCellProductTwo
    fourFiveMovingSimplexActivePhysicalIntegralTwo
  calc
    (∑ p ∈ Finset.Ioc A Y,
        ∑ q ∈ Finset.Ioc A Y,
          ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
            fourFiveLogLogLebesgueDensity x *
              (∫ z in (((q - 1 : Nat) : Real))..(q : Real),
                fourFiveLogLogLebesgueDensity z *
                  fourFiveRealMovingSimplexKernelTwo A y u x z)) =
      ∑ p ∈ Finset.Ioc A Y,
        ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
          ∑ q ∈ Finset.Ioc A Y,
            fourFiveLogLogLebesgueDensity x *
              (∫ z in (((q - 1 : Nat) : Real))..(q : Real),
                fourFiveLogLogLebesgueDensity z *
                  fourFiveRealMovingSimplexKernelTwo A y u x z) := by
          apply Finset.sum_congr rfl
          intro p hp
          symm
          exact intervalIntegral.integral_finset_sum
            (fun q hq =>
              intervalIntegrable_fourFiveRealMovingSimplexTwo_partial_cell
                (u := u) hy hyA hp hq)
    _ = ∑ p ∈ Finset.Ioc A Y,
        ∫ x in (((p - 1 : Nat) : Real))..(p : Real),
          fourFiveLogLogLebesgueDensity x *
            (∫ z in (A : Real)..(Y : Real),
              fourFiveLogLogLebesgueDensity z *
                fourFiveRealMovingSimplexKernelTwo A y u x z) := by
          apply Finset.sum_congr rfl
          intro p hp
          apply intervalIntegral.integral_congr_ae
          filter_upwards with x
          intro hx
          rw [← Finset.mul_sum]
          apply congrArg
            (fun v : Real => fourFiveLogLogLebesgueDensity x * v)
          exact fourFiveTwo_inner_cell_union hy hyA hAY hp hx
    _ = ∫ x in (A : Real)..(Y : Real),
        fourFiveLogLogLebesgueDensity x *
          (∫ z in (A : Real)..(Y : Real),
            fourFiveLogLogLebesgueDensity z *
              fourFiveRealMovingSimplexKernelTwo A y u x z) :=
      sum_fourFiveUnitCellIntegrals_eq_interval hAY
        (fun p hp => intervalIntegrable_fourFiveTwo_active_union_cell
          hy hyA hAY hp)













/-! ## Joint integrability on the finite active box -/

private theorem iUnion_fourFiveUnitCells_eq_Ioc
    (A Y : Nat) :
    (⋃ k ∈ Set.Ico A Y,
        Set.Ioc (k : Real) ((k + 1 : Nat) : Real)) =
      Set.Ioc (A : Real) (Y : Real) := by
  have hmono : Monotone (fun k : Nat => (k : Real)) := by
    intro a b hab
    exact Nat.cast_le.mpr hab
  simpa [Nat.cast_succ] using
    hmono.biUnion_Ico_Ioc_map_succ A Y

/-- The two-coordinate real density is integrable on the whole finite box.
The proof is a finite union of the literal unit-cell integrability results
used above; no global domination or limiting argument is introduced. -/
theorem integrableOn_fourFiveRealMovingSimplexDensityTwo_activeBox
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    IntegrableOn
      (fun p : Real × Real =>
        fourFiveLogLogLebesgueDensity p.1 *
          fourFiveLogLogLebesgueDensity p.2 *
            fourFiveRealMovingSimplexKernelTwo A y u p.1 p.2)
      (Set.Ioc (A : Real) (Y : Real) ×ˢ
        Set.Ioc (A : Real) (Y : Real)) volume := by
  let C : Nat -> Set Real := fun k =>
    Set.Ioc (k : Real) ((k + 1 : Nat) : Real)
  let f : Real × Real -> Real := fun p =>
    fourFiveLogLogLebesgueDensity p.1 *
      fourFiveLogLogLebesgueDensity p.2 *
        fourFiveRealMovingSimplexKernelTwo A y u p.1 p.2
  change IntegrableOn f
    (Set.Ioc (A : Real) (Y : Real) ×ˢ
      Set.Ioc (A : Real) (Y : Real)) volume
  have hunion : (⋃ k ∈ Set.Ico A Y, C k) =
      Set.Ioc (A : Real) (Y : Real) := by
    simpa [C] using iUnion_fourFiveUnitCells_eq_Ioc A Y
  have hbox :
      (Set.Ioc (A : Real) (Y : Real) ×ˢ
        Set.Ioc (A : Real) (Y : Real)) =
        ⋃ p ∈ Set.Ico A Y, ⋃ q ∈ Set.Ico A Y, C p ×ˢ C q := by
    rw [← hunion]
    ext z
    simp only [Set.mem_prod, Set.mem_iUnion, exists_prop]
    tauto
  rw [hbox, integrableOn_finite_biUnion (Set.finite_Ico A Y)]
  intro p hp
  rw [integrableOn_finite_biUnion (Set.finite_Ico A Y)]
  intro q hq
  have hp' : p + 1 ∈ Finset.Ioc A Y := by
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_succ_of_le hp.1, Nat.succ_le_iff.mpr hp.2⟩
  have hq' : q + 1 ∈ Finset.Ioc A Y := by
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_succ_of_le hq.1, Nat.succ_le_iff.mpr hq.2⟩
  have hcell := integrable_fourFiveRealMovingSimplexDensityTwo_cell
    (u := u) hy hyA hp' hq'
  rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
  simpa [C, f, fourFiveRealMovingSimplexDensityTwo,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hcell

/-- The analogous finite-box integrability statement in three coordinates. -/
theorem integrableOn_fourFiveRealMovingSimplexDensityThree_activeBox
    {A Y y : Nat} {u : Real}
    (hy : 2 <= y) (hyA : y <= A) :
    IntegrableOn
      (fun p : (Real × Real) × Real =>
        fourFiveLogLogLebesgueDensity p.1.1 *
          fourFiveLogLogLebesgueDensity p.1.2 *
            fourFiveLogLogLebesgueDensity p.2 *
              fourFiveRealMovingSimplexKernelThree A y u
                p.1.1 p.1.2 p.2)
      ((Set.Ioc (A : Real) (Y : Real) ×ˢ
          Set.Ioc (A : Real) (Y : Real)) ×ˢ
        Set.Ioc (A : Real) (Y : Real)) volume := by
  let C : Nat -> Set Real := fun k =>
    Set.Ioc (k : Real) ((k + 1 : Nat) : Real)
  let f : (Real × Real) × Real -> Real := fun p =>
    fourFiveLogLogLebesgueDensity p.1.1 *
      fourFiveLogLogLebesgueDensity p.1.2 *
        fourFiveLogLogLebesgueDensity p.2 *
          fourFiveRealMovingSimplexKernelThree A y u p.1.1 p.1.2 p.2
  change IntegrableOn f
    ((Set.Ioc (A : Real) (Y : Real) ×ˢ
        Set.Ioc (A : Real) (Y : Real)) ×ˢ
      Set.Ioc (A : Real) (Y : Real)) volume
  have hunion : (⋃ k ∈ Set.Ico A Y, C k) =
      Set.Ioc (A : Real) (Y : Real) := by
    simpa [C] using iUnion_fourFiveUnitCells_eq_Ioc A Y
  have hbox :
      ((Set.Ioc (A : Real) (Y : Real) ×ˢ
          Set.Ioc (A : Real) (Y : Real)) ×ˢ
        Set.Ioc (A : Real) (Y : Real)) =
        ⋃ p ∈ Set.Ico A Y, ⋃ q ∈ Set.Ico A Y,
          ⋃ r ∈ Set.Ico A Y, (C p ×ˢ C q) ×ˢ C r := by
    rw [← hunion]
    ext z
    simp only [Set.mem_prod, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨⟨p, hp, hzp⟩, ⟨q, hq, hzq⟩⟩,
        ⟨r, hr, hzr⟩⟩
      exact ⟨p, hp, q, hq, r, hr, ⟨⟨hzp, hzq⟩, hzr⟩⟩
    · rintro ⟨p, hp, q, hq, r, hr, ⟨⟨hzp, hzq⟩, hzr⟩⟩
      exact ⟨⟨⟨p, hp, hzp⟩, ⟨q, hq, hzq⟩⟩,
        ⟨r, hr, hzr⟩⟩
  rw [hbox, integrableOn_finite_biUnion (Set.finite_Ico A Y)]
  intro p hp
  rw [integrableOn_finite_biUnion (Set.finite_Ico A Y)]
  intro q hq
  rw [integrableOn_finite_biUnion (Set.finite_Ico A Y)]
  intro r hr
  have hp' : p + 1 ∈ Finset.Ioc A Y := by
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_succ_of_le hp.1, Nat.succ_le_iff.mpr hp.2⟩
  have hq' : q + 1 ∈ Finset.Ioc A Y := by
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_succ_of_le hq.1, Nat.succ_le_iff.mpr hq.2⟩
  have hr' : r + 1 ∈ Finset.Ioc A Y := by
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_succ_of_le hr.1, Nat.succ_le_iff.mpr hr.2⟩
  have hcell := integrable_fourFiveRealMovingSimplexDensityThree_cell
    (u := u) hy hyA hp' hq' hr'
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
    IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict]
  simpa [C, f, fourFiveRealMovingSimplexDensityThree,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hcell

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveActiveLogCoordinate -/
section


/-!
# Active physical cells and logarithmic coordinates

This file isolates the exact change of variables used after the finite
right-endpoint cell telescope.  For every positive number of preceding
coordinates, the coordinatewise map

`s_i ↦ exp (log y * s_i)`

sends the strict logarithmic moving simplex onto the physical active
region.  Its Jacobian cancels the factors `dx_i / (x_i log x_i)` exactly.
The strict and closed logarithmic simplexes differ only on the frontier of
a convex set, hence have the same Lebesgue integral.  No limiting mesh or
convergence statement is used.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## Strict and physical moving simplexes -/









theorem measurableSet_fourFivePhysicalActiveMovingSimplex
    (m y : Nat) (u : Real) :
    MeasurableSet (fourFivePhysicalActiveMovingSimplex m y u) := by
  have hcoord : MeasurableSet
      {x : Fin m -> Real | ∀ i, (y : Real) < x i} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) measurableSet_Ioi
  have hsum : Measurable
      (fun x : Fin m -> Real =>
        ∑ i, fourFiveRealLogCoordinate y (x i)) :=
    Finset.measurable_sum _ fun i _hi =>
      (measurable_fourFiveRealLogCoordinate y).comp
        (measurable_pi_apply i)
  convert hcoord.inter (hsum measurableSet_Iio) using 1













theorem measurableSet_fourFivePhysicalActiveMovingSimplexOne
    (y : Nat) (u : Real) :
    MeasurableSet (fourFivePhysicalActiveMovingSimplexOne y u) := by
  exact (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt
      (measurable_fourFiveRealLogCoordinate y) measurable_const)

theorem measurableSet_fourFivePhysicalActiveMovingSimplexTwo
    (y : Nat) (u : Real) :
    MeasurableSet (fourFivePhysicalActiveMovingSimplexTwo y u) := by
  have hx : Measurable (fun p : Real × Real =>
      fourFiveRealLogCoordinate y p.1) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_fst
  have hz : Measurable (fun p : Real × Real =>
      fourFiveRealLogCoordinate y p.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (hx.add hz) measurable_const))

theorem measurableSet_fourFivePhysicalActiveMovingSimplexThree
    (y : Nat) (u : Real) :
    MeasurableSet (fourFivePhysicalActiveMovingSimplexThree y u) := by
  have hx : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealLogCoordinate y p.1.1) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_fst.comp measurable_fst)
  have hz : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealLogCoordinate y p.1.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_snd.comp measurable_fst)
  have hw : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealLogCoordinate y p.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_snd
  exact (measurableSet_lt measurable_const
      (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_lt measurable_const
      (measurable_snd.comp measurable_fst)).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt ((hx.add hz).add hw) measurable_const)))





theorem fourFiveFinThreeArrow_measurePreserving :
    MeasurePreserving fourFiveFinThreeArrow volume volume := by
  have h0 := volume_preserving_piFinSuccAbove
    (fun _ : Fin 3 => Real) (0 : Fin 3)
  have h1 := (MeasurePreserving.id (volume : Measure Real)).prod
    (volume_preserving_finTwoArrow Real)
  have h2 :=
    (volume_preserving_prodAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (Real × Real) × Real ≃ᵐ Real × (Real × Real))).symm
  simpa [fourFiveFinThreeArrow] using h2.comp (h1.comp h0)

private theorem lt_of_fourFiveRealLogCoordinate_lt
    {y : Nat} (hy : 2 <= y) {x b : Real}
    (hx : 0 < x) (hb : 0 < b)
    (h : fourFiveRealLogCoordinate y x <
      fourFiveRealLogCoordinate y b) :
    x < b := by
  have hlogy : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hlog : Real.log x < Real.log b := by
    exact (div_lt_div_iff_of_pos_right hlogy).mp h
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ < Real.exp (Real.log b) := Real.exp_lt_exp.mpr hlog
    _ = b := Real.exp_log hb

private theorem one_lt_fourFiveRealLogCoordinate_of_lt
    {y : Nat} (hy : 2 <= y) {x : Real}
    (hx : (y : Real) < x) :
    1 < fourFiveRealLogCoordinate y x := by
  have hypos : 0 < (y : Real) := by
    exact_mod_cast (show 0 < y by omega)
  have hlogpos : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hloglt : Real.log (y : Real) < Real.log x :=
    Real.strictMonoOn_log hypos (hypos.trans hx) hx
  unfold fourFiveRealLogCoordinate
  exact (lt_div_iff₀ hlogpos).mpr (by simpa only [one_mul] using hloglt)







theorem image_fourFivePhysicalActiveMovingSimplex_finOne
    (y : Nat) (u : Real) :
    MeasurableEquiv.funUnique (Fin 1) Real ''
        fourFivePhysicalActiveMovingSimplex 1 y u =
      fourFivePhysicalActiveMovingSimplexOne y u := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa [fourFivePhysicalActiveMovingSimplex,
      fourFivePhysicalActiveMovingSimplexOne,
      Fin.sum_univ_one] using hs
  · intro hx
    refine ⟨(MeasurableEquiv.funUnique (Fin 1) Real).symm x, ?_,
      (MeasurableEquiv.funUnique (Fin 1) Real).apply_symm_apply x⟩
    simpa [fourFivePhysicalActiveMovingSimplex,
      fourFivePhysicalActiveMovingSimplexOne,
      Fin.sum_univ_one] using hx

theorem image_fourFivePhysicalActiveMovingSimplex_finTwo
    (y : Nat) (u : Real) :
    MeasurableEquiv.finTwoArrow ''
        fourFivePhysicalActiveMovingSimplex 2 y u =
      fourFivePhysicalActiveMovingSimplexTwo y u := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa [fourFivePhysicalActiveMovingSimplex,
      fourFivePhysicalActiveMovingSimplexTwo,
      Fin.forall_fin_two, Fin.sum_univ_two, and_assoc] using hs
  · intro hp
    refine ⟨MeasurableEquiv.finTwoArrow.symm p, ?_,
      MeasurableEquiv.finTwoArrow.apply_symm_apply p⟩
    simpa [fourFivePhysicalActiveMovingSimplex,
      fourFivePhysicalActiveMovingSimplexTwo,
      Fin.forall_fin_two, Fin.sum_univ_two, and_assoc] using hp

theorem image_fourFivePhysicalActiveMovingSimplex_finThree
    (y : Nat) (u : Real) :
    fourFiveFinThreeArrow ''
        fourFivePhysicalActiveMovingSimplex 3 y u =
      fourFivePhysicalActiveMovingSimplexThree y u := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa [fourFivePhysicalActiveMovingSimplex,
      fourFivePhysicalActiveMovingSimplexThree,
      Fin.forall_fin_succ, Fin.sum_univ_three, and_assoc] using hs
  · intro hp
    refine ⟨fourFiveFinThreeArrow.symm p, ?_,
      fourFiveFinThreeArrow.apply_symm_apply p⟩
    simpa [fourFivePhysicalActiveMovingSimplex,
      fourFivePhysicalActiveMovingSimplexThree,
      Fin.forall_fin_succ, Fin.sum_univ_three, and_assoc] using hp

theorem fourFivePhysicalActiveMovingSimplexKernel_one_eq_setIntegral
    (y : Nat) (u : Real) :
    fourFivePhysicalActiveMovingSimplexKernel 1 y u =
      ∫ x in fourFivePhysicalActiveMovingSimplexOne y u,
        fourFivePhysicalActiveIntegrandOne y u x := by
  let e := MeasurableEquiv.funUnique (Fin 1) Real
  let g := fourFivePhysicalActiveIntegrandOne y u
  have hmap := (volume_preserving_funUnique (Fin 1) Real).setIntegral_image_emb
    e.measurableEmbedding g (fourFivePhysicalActiveMovingSimplex 1 y u)
  unfold fourFivePhysicalActiveMovingSimplexKernel
  calc
    (∫ s in fourFivePhysicalActiveMovingSimplex 1 y u,
        fourFivePhysicalActiveMovingSimplexIntegrand 1 y u s) =
        ∫ s in fourFivePhysicalActiveMovingSimplex 1 y u, g (e s) := by
          apply setIntegral_congr_fun
            (measurableSet_fourFivePhysicalActiveMovingSimplex 1 y u)
          intro s _hs
          simp [g, e, fourFivePhysicalActiveMovingSimplexIntegrand,
            fourFivePhysicalActiveIntegrandOne]
    _ = ∫ x in e '' fourFivePhysicalActiveMovingSimplex 1 y u, g x :=
      hmap.symm
    _ = ∫ x in fourFivePhysicalActiveMovingSimplexOne y u,
        fourFivePhysicalActiveIntegrandOne y u x := by
      rw [image_fourFivePhysicalActiveMovingSimplex_finOne]

theorem fourFivePhysicalActiveMovingSimplexKernel_two_eq_setIntegral
    (y : Nat) (u : Real) :
    fourFivePhysicalActiveMovingSimplexKernel 2 y u =
      ∫ p in fourFivePhysicalActiveMovingSimplexTwo y u,
        fourFivePhysicalActiveIntegrandTwo y u p := by
  let e := MeasurableEquiv.finTwoArrow (α := Real)
  let g := fourFivePhysicalActiveIntegrandTwo y u
  have hmap := (volume_preserving_finTwoArrow Real).setIntegral_image_emb
    e.measurableEmbedding g (fourFivePhysicalActiveMovingSimplex 2 y u)
  unfold fourFivePhysicalActiveMovingSimplexKernel
  calc
    (∫ s in fourFivePhysicalActiveMovingSimplex 2 y u,
        fourFivePhysicalActiveMovingSimplexIntegrand 2 y u s) =
        ∫ s in fourFivePhysicalActiveMovingSimplex 2 y u, g (e s) := by
          apply setIntegral_congr_fun
            (measurableSet_fourFivePhysicalActiveMovingSimplex 2 y u)
          intro s _hs
          have hden :
              u - (fourFiveRealLogCoordinate y (s 0) +
                fourFiveRealLogCoordinate y (s 1)) =
                u - fourFiveRealLogCoordinate y (s 0) -
                  fourFiveRealLogCoordinate y (s 1) := by
            ring
          simp [g, e, fourFivePhysicalActiveMovingSimplexIntegrand,
            fourFivePhysicalActiveIntegrandTwo, Fin.prod_univ_two,
            Fin.sum_univ_two, hden]
    _ = ∫ p in e '' fourFivePhysicalActiveMovingSimplex 2 y u, g p :=
      hmap.symm
    _ = ∫ p in fourFivePhysicalActiveMovingSimplexTwo y u,
        fourFivePhysicalActiveIntegrandTwo y u p := by
      rw [image_fourFivePhysicalActiveMovingSimplex_finTwo]

theorem fourFivePhysicalActiveMovingSimplexKernel_three_eq_setIntegral
    (y : Nat) (u : Real) :
    fourFivePhysicalActiveMovingSimplexKernel 3 y u =
      ∫ p in fourFivePhysicalActiveMovingSimplexThree y u,
        fourFivePhysicalActiveIntegrandThree y u p := by
  let e := fourFiveFinThreeArrow
  let g := fourFivePhysicalActiveIntegrandThree y u
  have hmap := fourFiveFinThreeArrow_measurePreserving.setIntegral_image_emb
    e.measurableEmbedding g (fourFivePhysicalActiveMovingSimplex 3 y u)
  unfold fourFivePhysicalActiveMovingSimplexKernel
  calc
    (∫ s in fourFivePhysicalActiveMovingSimplex 3 y u,
        fourFivePhysicalActiveMovingSimplexIntegrand 3 y u s) =
        ∫ s in fourFivePhysicalActiveMovingSimplex 3 y u, g (e s) := by
          apply setIntegral_congr_fun
            (measurableSet_fourFivePhysicalActiveMovingSimplex 3 y u)
          intro s _hs
          have hden :
              u - (fourFiveRealLogCoordinate y (s 0) +
                fourFiveRealLogCoordinate y (s 1) +
                  fourFiveRealLogCoordinate y (s 2)) =
                u - fourFiveRealLogCoordinate y (s 0) -
                  fourFiveRealLogCoordinate y (s 1) -
                    fourFiveRealLogCoordinate y (s 2) := by
            ring
          simp [g, e, fourFivePhysicalActiveMovingSimplexIntegrand,
            fourFivePhysicalActiveIntegrandThree, Fin.prod_univ_three,
            Fin.sum_univ_three, hden]
    _ = ∫ p in e '' fourFivePhysicalActiveMovingSimplex 3 y u, g p :=
      hmap.symm
    _ = ∫ p in fourFivePhysicalActiveMovingSimplexThree y u,
        fourFivePhysicalActiveIntegrandThree y u p := by
      rw [image_fourFivePhysicalActiveMovingSimplex_finThree]

theorem fourFivePhysicalActiveMovingSimplexOne_subset_Ioc
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFivePhysicalActiveMovingSimplexOne y u ⊆
      Set.Ioc (y : Real) (B : Real) := by
  intro x hx
  have hxpos : 0 < x := by
    exact (by exact_mod_cast (show 0 < y by omega) :
      (0 : Real) < y).trans hx.1
  have hBpos : 0 < (B : Real) := by
    exact_mod_cast (show 0 < B by omega)
  have hcoord : fourFiveRealLogCoordinate y x <
      fourFiveRealLogCoordinate y (B : Real) := by
    linarith [hx.2, huB]
  exact ⟨hx.1,
    (lt_of_fourFiveRealLogCoordinate_lt
      (y := y) (x := x) (b := (B : Real))
      hy hxpos hBpos hcoord).le⟩

theorem fourFivePhysicalActiveMovingSimplexTwo_subset_box
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFivePhysicalActiveMovingSimplexTwo y u ⊆
      Set.Ioc (y : Real) (B : Real) ×ˢ Set.Ioc (y : Real) (B : Real) := by
  intro p hp
  have hBpos : 0 < (B : Real) := by
    exact_mod_cast (show 0 < B by omega)
  have hp1coord : 1 < fourFiveRealLogCoordinate y p.1 :=
    one_lt_fourFiveRealLogCoordinate_of_lt hy hp.1
  have hp2coord : 1 < fourFiveRealLogCoordinate y p.2 :=
    one_lt_fourFiveRealLogCoordinate_of_lt hy hp.2.1
  constructor
  · refine ⟨hp.1,
      (lt_of_fourFiveRealLogCoordinate_lt
        (y := y) (x := p.1) (b := (B : Real))
        hy ?_ hBpos ?_).le⟩
    · exact (by exact_mod_cast (show 0 < y by omega) :
        (0 : Real) < y).trans hp.1
    · linarith [hp.2.2, huB, hp2coord]
  · refine ⟨hp.2.1,
      (lt_of_fourFiveRealLogCoordinate_lt
        (y := y) (x := p.2) (b := (B : Real))
        hy ?_ hBpos ?_).le⟩
    · exact (by exact_mod_cast (show 0 < y by omega) :
        (0 : Real) < y).trans hp.2.1
    · linarith [hp.2.2, huB, hp1coord]

theorem fourFivePhysicalActiveMovingSimplexThree_subset_box
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFivePhysicalActiveMovingSimplexThree y u ⊆
      (Set.Ioc (y : Real) (B : Real) ×ˢ
        Set.Ioc (y : Real) (B : Real)) ×ˢ
          Set.Ioc (y : Real) (B : Real) := by
  intro p hp
  have hBpos : 0 < (B : Real) := by
    exact_mod_cast (show 0 < B by omega)
  have hp1coord : 1 < fourFiveRealLogCoordinate y p.1.1 :=
    one_lt_fourFiveRealLogCoordinate_of_lt hy hp.1
  have hp2coord : 1 < fourFiveRealLogCoordinate y p.1.2 :=
    one_lt_fourFiveRealLogCoordinate_of_lt hy hp.2.1
  have hp3coord : 1 < fourFiveRealLogCoordinate y p.2 :=
    one_lt_fourFiveRealLogCoordinate_of_lt hy hp.2.2.1
  constructor
  · constructor
    · refine ⟨hp.1,
        (lt_of_fourFiveRealLogCoordinate_lt
          (y := y) (x := p.1.1) (b := (B : Real))
          hy ?_ hBpos ?_).le⟩
      · exact (by exact_mod_cast (show 0 < y by omega) :
          (0 : Real) < y).trans hp.1
      · linarith [hp.2.2.2, huB, hp2coord, hp3coord]
    · refine ⟨hp.2.1,
        (lt_of_fourFiveRealLogCoordinate_lt
          (y := y) (x := p.1.2) (b := (B : Real))
          hy ?_ hBpos ?_).le⟩
      · exact (by exact_mod_cast (show 0 < y by omega) :
          (0 : Real) < y).trans hp.2.1
      · linarith [hp.2.2.2, huB, hp1coord, hp3coord]
  · refine ⟨hp.2.2.1,
      (lt_of_fourFiveRealLogCoordinate_lt
        (y := y) (x := p.2) (b := (B : Real))
        hy ?_ hBpos ?_).le⟩
    · exact (by exact_mod_cast (show 0 < y by omega) :
        (0 : Real) < y).trans hp.2.2.1
    · linarith [hp.2.2.2, huB, hp1coord, hp2coord]

theorem fourFiveStrictLogarithmicMovingSimplex_subset_closed
    (m : Nat) (u : Real) :
    fourFiveStrictLogarithmicMovingSimplex m u ⊆
      fourFiveLogarithmicMovingSimplex m u := by
  intro s hs
  exact ⟨fun i => (hs.1 i).le, hs.2.le⟩

theorem isOpen_fourFiveStrictLogarithmicMovingSimplex
    (m : Nat) (u : Real) :
    IsOpen (fourFiveStrictLogarithmicMovingSimplex m u) := by
  have hcoord : IsOpen {s : Fin m -> Real | ∀ i, 1 < s i} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hsum : IsOpen {s : Fin m -> Real | (∑ i, s i) < u - 1} :=
    isOpen_lt
      (continuous_finset_sum Finset.univ fun i _hi => continuous_apply i)
      continuous_const
  convert hcoord.inter hsum using 1

theorem isClosed_fourFiveLogarithmicMovingSimplex
    (m : Nat) (u : Real) :
    IsClosed (fourFiveLogarithmicMovingSimplex m u) := by
  have hcoord : IsClosed {s : Fin m -> Real | ∀ i, 1 <= s i} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)
  have hsum : IsClosed {s : Fin m -> Real | (∑ i, s i) <= u - 1} :=
    isClosed_le
      (continuous_finset_sum Finset.univ fun i _hi => continuous_apply i)
      continuous_const
  convert hcoord.inter hsum using 1

theorem convex_fourFiveLogarithmicMovingSimplex
    (m : Nat) (u : Real) :
    Convex Real (fourFiveLogarithmicMovingSimplex m u) := by
  rw [convex_iff_add_mem]
  intro a ha b hb c d hc hd hcd
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      1 = c * 1 + d * 1 := by rw [← add_mul, hcd, one_mul]
      _ <= c * a i + d * b i :=
        add_le_add
          (mul_le_mul_of_nonneg_left (ha.1 i) hc)
          (mul_le_mul_of_nonneg_left (hb.1 i) hd)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      c * (∑ i, a i) + d * (∑ i, b i) <=
          c * (u - 1) + d * (u - 1) :=
        add_le_add
          (mul_le_mul_of_nonneg_left ha.2 hc)
          (mul_le_mul_of_nonneg_left hb.2 hd)
      _ = u - 1 := by rw [← add_mul, hcd, one_mul]





theorem fourFiveCoordinateSumCLM_surjective
    {m : Nat} (hm : 1 <= m) :
    Function.Surjective (fourFiveCoordinateSumCLM m) := by
  classical
  haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro r
  let s : Fin m -> Real := Pi.single (0 : Fin m) r
  refine ⟨s, ?_⟩
  simp [s]

/-- Every interior point of the closed moving simplex has all inequalities
strict.  Only this inclusion is needed: the reverse inclusion is not used
in the null-frontier argument. -/
theorem interior_fourFiveLogarithmicMovingSimplex_subset_strict
    {m : Nat} (hm : 1 <= m) (u : Real) :
    interior (fourFiveLogarithmicMovingSimplex m u) ⊆
      fourFiveStrictLogarithmicMovingSimplex m u := by
  intro s hs
  constructor
  · intro i
    let p : (Fin m -> Real) →L[Real] Real :=
      ContinuousLinearMap.proj i
    have hsub : fourFiveLogarithmicMovingSimplex m u ⊆
        p ⁻¹' Set.Ici 1 := by
      intro z hz
      exact hz.1 i
    have hi : s ∈ interior (p ⁻¹' Set.Ici 1) :=
      interior_mono hsub hs
    have hopen : IsOpenMap p :=
      p.isOpenMap (LinearMap.proj_surjective i)
    rw [← hopen.preimage_interior_eq_interior_preimage p.continuous,
      interior_Ici] at hi
    exact hi
  · let S := fourFiveCoordinateSumCLM m
    have hsub : fourFiveLogarithmicMovingSimplex m u ⊆
        S ⁻¹' Set.Iic (u - 1) := by
      intro z hz
      simpa [S] using hz.2
    have hi : s ∈ interior (S ⁻¹' Set.Iic (u - 1)) :=
      interior_mono hsub hs
    have hopen : IsOpenMap S :=
      S.isOpenMap (fourFiveCoordinateSumCLM_surjective hm)
    rw [← hopen.preimage_interior_eq_interior_preimage S.continuous,
      interior_Iic] at hi
    simpa [S] using hi

theorem fourFiveStrictLogarithmicMovingSimplex_ae_eq_closed
    {m : Nat} (hm : 1 <= m) (u : Real) :
    fourFiveStrictLogarithmicMovingSimplex m u =ᵐ[volume]
      fourFiveLogarithmicMovingSimplex m u := by
  have hclosed := isClosed_fourFiveLogarithmicMovingSimplex m u
  have hfrontier : volume
      (frontier (fourFiveLogarithmicMovingSimplex m u)) = 0 :=
    (convex_fourFiveLogarithmicMovingSimplex m u).addHaar_frontier volume
  have hdiff : volume
      (fourFiveLogarithmicMovingSimplex m u \
        fourFiveStrictLogarithmicMovingSimplex m u) = 0 := by
    refine measure_mono_null ?_ hfrontier
    intro s hs
    rw [frontier, hclosed.closure_eq]
    exact ⟨hs.1, fun his => hs.2
      (interior_fourFiveLogarithmicMovingSimplex_subset_strict hm u his)⟩
  apply ae_eq_set.mpr
  constructor
  · rw [diff_eq_empty.mpr
      (fourFiveStrictLogarithmicMovingSimplex_subset_closed m u),
      measure_empty]
  · exact hdiff

theorem fourFiveStrictLogarithmicMovingSimplexKernel_eq_closed
    {m : Nat} (hm : 1 <= m) (u : Real) :
    (∫ s in fourFiveStrictLogarithmicMovingSimplex m u,
      fourFiveLogarithmicMovingSimplexIntegrand m u s) =
      fourFiveLogarithmicMovingSimplexKernel m u := by
  unfold fourFiveLogarithmicMovingSimplexKernel
  exact setIntegral_congr_set
    (fourFiveStrictLogarithmicMovingSimplex_ae_eq_closed hm u)

/-! ## The coordinatewise exponential map and its Jacobian -/





theorem hasFDerivAt_fourFiveLogCoordinateExpMap
    (m : Nat) (y : Nat) (s : Fin m -> Real) :
    HasFDerivAt (fourFiveLogCoordinateExpMap m y)
      (fourFiveLogCoordinateExpDerivative m y s) s := by
  rw [fourFiveLogCoordinateExpDerivative, hasFDerivAt_pi]
  intro i
  convert (Real.hasDerivAt_exp _).hasFDerivAt.comp s
    ((hasFDerivAt_apply i s).const_smul (Real.log (y : Real))) using 1
  ext v
  simp
  ring

theorem det_fourFiveLogCoordinateExpDerivative
    (m : Nat) (y : Nat) (s : Fin m -> Real) :
    (fourFiveLogCoordinateExpDerivative m y s).det =
      ∏ i, (Real.log (y : Real) *
        Real.exp (Real.log (y : Real) * s i)) := by
  simp [fourFiveLogCoordinateExpDerivative, ContinuousLinearMap.det_pi]

theorem fourFiveLogCoordinateExpMap_injective
    {m y : Nat} (hy : 2 <= y) :
    Function.Injective (fourFiveLogCoordinateExpMap m y) := by
  have hlog : Real.log (y : Real) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < y by omega)))
  intro s t hst
  funext i
  have hi := congrFun hst i
  have hexp : Real.log (y : Real) * s i =
      Real.log (y : Real) * t i := Real.exp_injective hi
  exact (mul_left_cancel₀ hlog hexp)



theorem image_fourFiveStrictLogarithmicSimplex_exp_eq_physical
    {m y : Nat} (hy : 2 <= y) (u : Real) :
    fourFiveLogCoordinateExpMap m y ''
        fourFiveStrictLogarithmicMovingSimplex m u =
      fourFivePhysicalActiveMovingSimplex m y u := by
  have hypos : 0 < (y : Real) := by exact_mod_cast (show 0 < y by omega)
  have hlogpos : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    constructor
    · intro i
      calc
        (y : Real) = Real.exp (Real.log (y : Real)) :=
          (Real.exp_log hypos).symm
        _ < Real.exp (Real.log (y : Real) * s i) :=
          Real.exp_lt_exp.mpr (by nlinarith [hs.1 i])
    · simpa [fourFiveRealLogCoordinate_expMap hy] using hs.2
  · intro hx
    let s : Fin m -> Real := fun i => fourFiveRealLogCoordinate y (x i)
    refine ⟨s, ?_, ?_⟩
    · constructor
      · intro i
        have hloglt : Real.log (y : Real) < Real.log (x i) :=
          Real.strictMonoOn_log
            (by simpa only [Set.mem_Ioi] using hypos)
            (hypos.trans (hx.1 i)) (hx.1 i)
        unfold s fourFiveRealLogCoordinate
        exact (lt_div_iff₀ hlogpos).mpr (by simpa [one_mul] using hloglt)
      · exact hx.2
    · funext i
      unfold fourFiveLogCoordinateExpMap s fourFiveRealLogCoordinate
      have hxi : 0 < x i := hypos.trans (hx.1 i)
      rw [mul_div_cancel₀ _ hlogpos.ne', Real.exp_log hxi]

theorem abs_det_fourFiveLogCoordinateExpDerivative
    {m y : Nat} (hy : 2 <= y) (s : Fin m -> Real) :
    abs (fourFiveLogCoordinateExpDerivative m y s).det =
      ∏ i, (Real.log (y : Real) *
        Real.exp (Real.log (y : Real) * s i)) := by
  rw [det_fourFiveLogCoordinateExpDerivative,
    abs_of_pos (Finset.prod_pos fun i _hi =>
      mul_pos
        (Real.log_pos (by exact_mod_cast (show 1 < y by omega)))
        (Real.exp_pos _))]

theorem fourFive_expJacobian_mul_physicalIntegrand
    {m y : Nat} (hy : 2 <= y) {u : Real}
    {s : Fin m -> Real}
    (hs : s ∈ fourFiveStrictLogarithmicMovingSimplex m u) :
    abs (fourFiveLogCoordinateExpDerivative m y s).det *
        fourFivePhysicalActiveMovingSimplexIntegrand m y u
          (fourFiveLogCoordinateExpMap m y s) =
      fourFiveLogarithmicMovingSimplexIntegrand m u s := by
  have hlogpos : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hfactor (i : Fin m) :
      (Real.log (y : Real) *
          Real.exp (Real.log (y : Real) * s i)) *
        fourFiveLogLogLebesgueDensity
          (fourFiveLogCoordinateExpMap m y s i) = (s i)⁻¹ := by
    have hsi : s i ≠ 0 := ne_of_gt (zero_lt_one.trans (hs.1 i))
    unfold fourFiveLogLogLebesgueDensity fourFiveLogCoordinateExpMap
    rw [Real.log_exp]
    field_simp [hlogpos.ne', hsi]
  rw [abs_det_fourFiveLogCoordinateExpDerivative hy]
  unfold fourFivePhysicalActiveMovingSimplexIntegrand
    fourFiveLogarithmicMovingSimplexIntegrand
  simp_rw [fourFiveRealLogCoordinate_expMap hy]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]

/-- Exact physical-to-logarithmic identification on the active region.
The final equality includes the strict-face boundary: it is null because it
lies in the frontier of the closed convex moving simplex. -/
theorem fourFivePhysicalActiveMovingSimplexKernel_eq_logarithmic
    {m y : Nat} (hm : 1 <= m) (hy : 2 <= y) (u : Real) :
    fourFivePhysicalActiveMovingSimplexKernel m y u =
      fourFiveLogarithmicMovingSimplexKernel m u := by
  have himage := image_fourFiveStrictLogarithmicSimplex_exp_eq_physical
    (m := m) hy u
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul
    volume (isOpen_fourFiveStrictLogarithmicMovingSimplex m u).measurableSet
    (fun s _hs =>
      (hasFDerivAt_fourFiveLogCoordinateExpMap m y s).hasFDerivWithinAt)
    (fourFiveLogCoordinateExpMap_injective (m := m) hy).injOn
    (fourFivePhysicalActiveMovingSimplexIntegrand m y u)
  unfold fourFivePhysicalActiveMovingSimplexKernel
  rw [← himage, hchange]
  rw [← fourFiveStrictLogarithmicMovingSimplexKernel_eq_closed hm u]
  apply setIntegral_congr_fun
    (isOpen_fourFiveStrictLogarithmicMovingSimplex m u).measurableSet
  intro s hs
  simpa only [smul_eq_mul] using
    fourFive_expJacobian_mul_physicalIntegrand hy hs

/-! ## The literal finite cells equal the logarithmic kernel -/

/-- In one coordinate, the finite union `(y,B]` contains the entire strict
active support as soon as `u <= log_y B`. -/
theorem fourFiveMovingFaceRealCellIntegralSum_eq_physicalActiveKernel
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveMovingFaceRealCellIntegralSum y B y u 0 =
      fourFivePhysicalActiveMovingSimplexKernel 1 y u := by
  let S := fourFivePhysicalActiveMovingSimplexOne y u
  let box := Set.Ioc (y : Real) (B : Real)
  let f : Real -> Real := fun x =>
    fourFiveLogLogLebesgueDensity x *
      fourFiveRealMovingSimplexKernelOne y y u x
  let g := fourFivePhysicalActiveIntegrandOne y u
  have hyB' : (y : Real) <= (B : Real) := by exact_mod_cast hyB
  have hSbox : S ⊆ box :=
    fourFivePhysicalActiveMovingSimplexOne_subset_Ioc hy hyB huB
  have hzero : ∀ x ∈ box \ S, f x = 0 := by
    intro x hx
    unfold f fourFiveRealMovingSimplexKernelOne
      fourFiveRealMovingFaceKernel
    rw [if_neg]
    · ring
    · intro hactive
      apply hx.2
      exact ⟨hactive.1, by linarith [hactive.2]⟩
  have hrestrict : (∫ x in box, f x) = ∫ x in S, f x :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero
      measurableSet_Ioc hSbox hzero
  rw [fourFiveMovingFaceRealCellIntegralSum_eq_interval hy le_rfl hyB,
    intervalIntegral.integral_of_le hyB']
  change (∫ x in box, f x) = _
  calc
    (∫ x in box, f x) = ∫ x in S, f x := hrestrict
    _ = ∫ x in S, g x := by
      apply setIntegral_congr_fun
        (measurableSet_fourFivePhysicalActiveMovingSimplexOne y u)
      intro x hx
      unfold f g fourFivePhysicalActiveIntegrandOne
        fourFiveRealMovingSimplexKernelOne fourFiveRealMovingFaceKernel
        fourFiveRealMovingFaceReciprocal
      rw [if_pos ⟨hx.1, by linarith [hx.2]⟩]
      ring
    _ = fourFivePhysicalActiveMovingSimplexKernel 1 y u :=
      (fourFivePhysicalActiveMovingSimplexKernel_one_eq_setIntegral y u).symm

theorem fourFiveMovingSimplexActivePhysicalIntegralTwo_eq_physicalActiveKernel
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveMovingSimplexActivePhysicalIntegralTwo y B y u =
      fourFivePhysicalActiveMovingSimplexKernel 2 y u := by
  let S := fourFivePhysicalActiveMovingSimplexTwo y u
  let box := Set.Ioc (y : Real) (B : Real)
  let f : Real × Real -> Real := fun p =>
    fourFiveLogLogLebesgueDensity p.1 *
      fourFiveLogLogLebesgueDensity p.2 *
        fourFiveRealMovingSimplexKernelTwo y y u p.1 p.2
  let g := fourFivePhysicalActiveIntegrandTwo y u
  have hyB' : (y : Real) <= (B : Real) := by exact_mod_cast hyB
  have hSbox : S ⊆ box ×ˢ box :=
    fourFivePhysicalActiveMovingSimplexTwo_subset_box hy hyB huB
  have hzero : ∀ p ∈ (box ×ˢ box) \ S, f p = 0 := by
    intro p hp
    unfold f fourFiveRealMovingSimplexKernelTwo
    rw [if_neg]
    · ring
    · intro hactive
      exact hp.2 hactive
  have hjointVolume :=
    integrableOn_fourFiveRealMovingSimplexDensityTwo_activeBox
      (A := y) (Y := B) (y := y) (u := u) hy le_rfl
  have hjoint : IntegrableOn f (box ×ˢ box)
      ((volume : Measure Real).prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [f, box] using hjointVolume
  have hfub := setIntegral_prod f hjoint
  have hrestrict : (∫ p in box ×ˢ box, f p) = ∫ p in S, f p :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero
      (measurableSet_Ioc.prod measurableSet_Ioc) hSbox hzero
  unfold fourFiveMovingSimplexActivePhysicalIntegralTwo
  rw [intervalIntegral.integral_of_le hyB']
  simp_rw [intervalIntegral.integral_of_le hyB']
  change (∫ x in box,
    fourFiveLogLogLebesgueDensity x *
      ∫ z in box, fourFiveLogLogLebesgueDensity z *
        fourFiveRealMovingSimplexKernelTwo y y u x z) = _
  calc
    (∫ x in box,
        fourFiveLogLogLebesgueDensity x *
          ∫ z in box, fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo y y u x z) =
        ∫ p in box ×ˢ box, f p := by
          simpa [f, MeasureTheory.integral_const_mul, mul_assoc] using hfub.symm
    _ = ∫ p in S, f p := hrestrict
    _ = ∫ p in S, g p := by
      apply setIntegral_congr_fun
        (measurableSet_fourFivePhysicalActiveMovingSimplexTwo y u)
      intro p hp
      unfold f g fourFivePhysicalActiveIntegrandTwo
        fourFiveRealMovingSimplexKernelTwo
      have hactive :
          (y : Real) < p.1 ∧ (y : Real) < p.2 ∧
            fourFiveRealLogCoordinate y p.1 +
              fourFiveRealLogCoordinate y p.2 < u - 1 := by
        simpa [S, fourFivePhysicalActiveMovingSimplexTwo] using hp
      rw [if_pos hactive]
    _ = fourFivePhysicalActiveMovingSimplexKernel 2 y u :=
      (fourFivePhysicalActiveMovingSimplexKernel_two_eq_setIntegral y u).symm

theorem fourFiveMovingSimplexActivePhysicalIntegralThree_eq_physicalActiveKernel
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveMovingSimplexActivePhysicalIntegralThree y B y u =
      fourFivePhysicalActiveMovingSimplexKernel 3 y u := by
  let S := fourFivePhysicalActiveMovingSimplexThree y u
  let box := Set.Ioc (y : Real) (B : Real)
  let boxTwo := box ×ˢ box
  let f : (Real × Real) × Real -> Real := fun p =>
    fourFiveLogLogLebesgueDensity p.1.1 *
      fourFiveLogLogLebesgueDensity p.1.2 *
        fourFiveLogLogLebesgueDensity p.2 *
          fourFiveRealMovingSimplexKernelThree y y u p.1.1 p.1.2 p.2
  let g := fourFivePhysicalActiveIntegrandThree y u
  have hyB' : (y : Real) <= (B : Real) := by exact_mod_cast hyB
  have hSbox : S ⊆ boxTwo ×ˢ box :=
    fourFivePhysicalActiveMovingSimplexThree_subset_box hy hyB huB
  have hzero : ∀ p ∈ (boxTwo ×ˢ box) \ S, f p = 0 := by
    intro p hp
    unfold f fourFiveRealMovingSimplexKernelThree
    rw [if_neg]
    · ring
    · intro hactive
      exact hp.2 hactive
  have hjointVolume :=
    integrableOn_fourFiveRealMovingSimplexDensityThree_activeBox
      (A := y) (Y := B) (y := y) (u := u) hy le_rfl
  have hjoint : IntegrableOn f (boxTwo ×ˢ box)
      ((volume : Measure (Real × Real)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [f, box, boxTwo] using hjointVolume
  have hfubLast := setIntegral_prod f hjoint
  have hjointRestrict : Integrable f
      ((volume.restrict boxTwo).prod (volume.restrict box)) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict] using hjoint
  have hpartialRestrict := hjointRestrict.integral_prod_left
  have hpartialVolume : IntegrableOn
      (fun p : Real × Real => ∫ w in box, f (p, w)) boxTwo volume := by
    simpa only [IntegrableOn] using hpartialRestrict
  have hpartial : IntegrableOn
      (fun p : Real × Real => ∫ w in box, f (p, w)) boxTwo
        ((volume : Measure Real).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hpartialVolume
  have hfubFirst := setIntegral_prod
    (fun p : Real × Real => ∫ w in box, f (p, w)) hpartial
  have hfub : (∫ p in boxTwo ×ˢ box, f p) =
      ∫ x in box, ∫ z in box, ∫ w in box, f ((x, z), w) := by
    calc
      (∫ p in boxTwo ×ˢ box, f p) =
          ∫ p in boxTwo, ∫ w in box, f (p, w) := hfubLast
      _ = ∫ x in box, ∫ z in box, ∫ w in box, f ((x, z), w) :=
        hfubFirst
  have hrestrict : (∫ p in boxTwo ×ˢ box, f p) = ∫ p in S, f p :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero
      ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc)
      hSbox hzero
  unfold fourFiveMovingSimplexActivePhysicalIntegralThree
  rw [intervalIntegral.integral_of_le hyB']
  simp_rw [intervalIntegral.integral_of_le hyB']
  change (∫ x in box,
    fourFiveLogLogLebesgueDensity x *
      ∫ z in box, fourFiveLogLogLebesgueDensity z *
        ∫ w in box, fourFiveLogLogLebesgueDensity w *
          fourFiveRealMovingSimplexKernelThree y y u x z w) = _
  calc
    (∫ x in box,
        fourFiveLogLogLebesgueDensity x *
          ∫ z in box, fourFiveLogLogLebesgueDensity z *
            ∫ w in box, fourFiveLogLogLebesgueDensity w *
              fourFiveRealMovingSimplexKernelThree y y u x z w) =
        ∫ p in boxTwo ×ˢ box, f p := by
          simpa [f, MeasureTheory.integral_const_mul, mul_assoc] using hfub.symm
    _ = ∫ p in S, f p := hrestrict
    _ = ∫ p in S, g p := by
      apply setIntegral_congr_fun
        (measurableSet_fourFivePhysicalActiveMovingSimplexThree y u)
      intro p hp
      unfold f g fourFivePhysicalActiveIntegrandThree
        fourFiveRealMovingSimplexKernelThree
      have hactive :
          (y : Real) < p.1.1 ∧ (y : Real) < p.1.2 ∧
            (y : Real) < p.2 ∧
            fourFiveRealLogCoordinate y p.1.1 +
                fourFiveRealLogCoordinate y p.1.2 +
              fourFiveRealLogCoordinate y p.2 < u - 1 := by
        simpa [S, fourFivePhysicalActiveMovingSimplexThree] using hp
      rw [if_pos hactive]
    _ = fourFivePhysicalActiveMovingSimplexKernel 3 y u :=
      (fourFivePhysicalActiveMovingSimplexKernel_three_eq_setIntegral y u).symm

theorem fourFiveMovingFaceRealCellIntegralSum_eq_logarithmicKernel
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveMovingFaceRealCellIntegralSum y B y u 0 =
      fourFiveLogarithmicMovingSimplexKernel 1 u := by
  rw [fourFiveMovingFaceRealCellIntegralSum_eq_physicalActiveKernel hy hyB huB,
    fourFivePhysicalActiveMovingSimplexKernel_eq_logarithmic
      (m := 1) (y := y) (u := u) (by omega) hy]

theorem fourFiveMovingSimplexIteratedRealCellProductTwo_eq_logarithmicKernel
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveMovingSimplexIteratedRealCellProductTwo y B y u =
      fourFiveLogarithmicMovingSimplexKernel 2 u := by
  rw [fourFiveMovingSimplexIteratedRealCellProductTwo_eq_activePhysical
      hy le_rfl hyB,
    fourFiveMovingSimplexActivePhysicalIntegralTwo_eq_physicalActiveKernel
      hy hyB huB,
    fourFivePhysicalActiveMovingSimplexKernel_eq_logarithmic
      (m := 2) (y := y) (u := u) (by omega) hy]

theorem fourFiveMovingSimplexIteratedRealCellProductThree_eq_logarithmicKernel
    {y B : Nat} {u : Real}
    (hy : 2 <= y) (hyB : y <= B)
    (huB : u <= fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveMovingSimplexIteratedRealCellProductThree y B y u =
      fourFiveLogarithmicMovingSimplexKernel 3 u := by
  rw [fourFiveMovingSimplexIteratedRealCellProductThree_eq_activePhysical
      hy le_rfl hyB,
    fourFiveMovingSimplexActivePhysicalIntegralThree_eq_physicalActiveKernel
      hy hyB huB,
    fourFivePhysicalActiveMovingSimplexKernel_eq_logarithmic
      (m := 3) (y := y) (u := u) (by omega) hy]

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveLebesgueCellAggregationBound -/
section


/-!
# Explicit bound for the Lebesgue-cell aggregation residual

The fixed physical box `(y,B]` is used as a measurable proxy under the
outer `t` integral.  The exact active-cell/log-coordinate results identify
that proxy with the logarithmic moving simplex whenever `t <= B`.  This
file then integrates the pointwise cell bounds, preserving the constants
`2`, `4`, and `6` in dimensions one, two, and three.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## Joint measurability in the outer parameter -/

private theorem measurable_fourFiveMovingFaceKernel_parameter
    (A y n : Nat) (c : Real) :
    Measurable (fun u : Real => fourFiveMovingFaceKernel A y u c n) := by
  by_cases hAn : A < n
  · have hactive : MeasurableSet
        {u : Real | fourFiveLogCoordinate y n < u - c - 1} :=
      measurableSet_lt measurable_const
        ((measurable_id.sub measurable_const).sub measurable_const)
    have hrecip : Measurable (fun u : Real =>
        (u - c - fourFiveLogCoordinate y n)⁻¹) :=
      ((measurable_id.sub measurable_const).sub measurable_const).inv
    simp only [fourFiveMovingFaceKernel, hAn, true_and]
    exact Measurable.ite hactive hrecip measurable_const
  · simp [fourFiveMovingFaceKernel, hAn]

private theorem measurable_fourFiveMovingSimplexKernelTwo_parameter
    (A y p q : Nat) :
    Measurable (fun u : Real =>
      fourFiveMovingSimplexKernelTwo A y u p q) := by
  by_cases hp : A < p
  · by_cases hq : A < q
    · have hactive : MeasurableSet {u : Real |
        fourFiveLogCoordinate y p + fourFiveLogCoordinate y q < u - 1} :=
        measurableSet_lt measurable_const
          (measurable_id.sub measurable_const)
      have hrecip : Measurable (fun u : Real =>
        (u - fourFiveLogCoordinate y p - fourFiveLogCoordinate y q)⁻¹) :=
        ((measurable_id.sub measurable_const).sub measurable_const).inv
      simp only [fourFiveMovingSimplexKernelTwo, hp, hq, true_and]
      exact Measurable.ite hactive hrecip measurable_const
    · simp [fourFiveMovingSimplexKernelTwo, hq]
  · simp [fourFiveMovingSimplexKernelTwo, hp]

private theorem measurable_fourFiveMovingSimplexKernelThree_parameter
    (A y p q r : Nat) :
    Measurable (fun u : Real =>
      fourFiveMovingSimplexKernelThree A y u p q r) := by
  by_cases hp : A < p
  · by_cases hq : A < q
    · by_cases hr : A < r
      · have hactive : MeasurableSet {u : Real |
            fourFiveLogCoordinate y p + fourFiveLogCoordinate y q +
              fourFiveLogCoordinate y r < u - 1} :=
          measurableSet_lt measurable_const
            (measurable_id.sub measurable_const)
        have hrecip : Measurable (fun u : Real =>
            (u - fourFiveLogCoordinate y p - fourFiveLogCoordinate y q -
              fourFiveLogCoordinate y r)⁻¹) :=
          (((measurable_id.sub measurable_const).sub measurable_const).sub
            measurable_const).inv
        simp only [fourFiveMovingSimplexKernelThree, hp, hq, hr, true_and]
        exact Measurable.ite hactive hrecip measurable_const
      · simp [fourFiveMovingSimplexKernelThree, hr]
    · simp [fourFiveMovingSimplexKernelThree, hq]
  · simp [fourFiveMovingSimplexKernelThree, hp]

private theorem measurable_fourFiveRealMovingSimplexKernelOne_joint
    (A y : Nat) :
    Measurable (fun p : Real × Real =>
      fourFiveRealMovingSimplexKernelOne A y p.1 p.2) := by
  unfold fourFiveRealMovingSimplexKernelOne fourFiveRealMovingFaceKernel
    fourFiveRealMovingFaceReciprocal
  have hcoord : Measurable (fun p : Real × Real =>
      fourFiveRealLogCoordinate y p.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp measurable_snd
  have hactive : MeasurableSet {p : Real × Real |
      (A : Real) < p.2 ∧
        fourFiveRealLogCoordinate y p.2 < p.1 - 0 - 1} :=
    (measurable_snd measurableSet_Ioi).inter
      (measurableSet_lt hcoord
        ((measurable_fst.sub measurable_const).sub measurable_const))
  have hrecip : Measurable (fun p : Real × Real =>
      (p.1 - 0 - fourFiveRealLogCoordinate y p.2)⁻¹) :=
    ((measurable_fst.sub measurable_const).sub hcoord).inv
  exact Measurable.ite hactive hrecip measurable_const

private theorem measurable_fourFiveRealMovingSimplexKernelTwo_joint
    (A y : Nat) :
    Measurable (fun p : Real × (Real × Real) =>
      fourFiveRealMovingSimplexKernelTwo A y p.1 p.2.1 p.2.2) := by
  have hx : Measurable (fun p : Real × (Real × Real) =>
      fourFiveRealLogCoordinate y p.2.1) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_fst.comp measurable_snd)
  have hz : Measurable (fun p : Real × (Real × Real) =>
      fourFiveRealLogCoordinate y p.2.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_snd.comp measurable_snd)
  have hactive : MeasurableSet {p : Real × (Real × Real) |
      (A : Real) < p.2.1 ∧ (A : Real) < p.2.2 ∧
        fourFiveRealLogCoordinate y p.2.1 +
          fourFiveRealLogCoordinate y p.2.2 < p.1 - 1} :=
    ((measurable_fst.comp measurable_snd) measurableSet_Ioi).inter
      (((measurable_snd.comp measurable_snd) measurableSet_Ioi).inter
        (measurableSet_lt (hx.add hz)
          (measurable_fst.sub measurable_const)))
  have hrecip : Measurable (fun p : Real × (Real × Real) =>
      (p.1 - fourFiveRealLogCoordinate y p.2.1 -
        fourFiveRealLogCoordinate y p.2.2)⁻¹) :=
    ((measurable_fst.sub hx).sub hz).inv
  unfold fourFiveRealMovingSimplexKernelTwo
  exact Measurable.ite hactive hrecip measurable_const

private theorem measurable_fourFiveRealMovingSimplexKernelThree_joint
    (A y : Nat) :
    Measurable (fun p : Real × ((Real × Real) × Real) =>
      fourFiveRealMovingSimplexKernelThree A y p.1
        p.2.1.1 p.2.1.2 p.2.2) := by
  have hx : Measurable (fun p : Real × ((Real × Real) × Real) =>
      fourFiveRealLogCoordinate y p.2.1.1) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hz : Measurable (fun p : Real × ((Real × Real) × Real) =>
      fourFiveRealLogCoordinate y p.2.1.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hw : Measurable (fun p : Real × ((Real × Real) × Real) =>
      fourFiveRealLogCoordinate y p.2.2) :=
    (measurable_fourFiveRealLogCoordinate y).comp
      (measurable_snd.comp measurable_snd)
  have hactive : MeasurableSet {p : Real × ((Real × Real) × Real) |
      (A : Real) < p.2.1.1 ∧ (A : Real) < p.2.1.2 ∧
        (A : Real) < p.2.2 ∧
        fourFiveRealLogCoordinate y p.2.1.1 +
          fourFiveRealLogCoordinate y p.2.1.2 +
            fourFiveRealLogCoordinate y p.2.2 < p.1 - 1} :=
    ((measurable_fst.comp (measurable_fst.comp measurable_snd))
      measurableSet_Ioi).inter
      (((measurable_snd.comp (measurable_fst.comp measurable_snd))
        measurableSet_Ioi).inter
        (((measurable_snd.comp measurable_snd) measurableSet_Ioi).inter
          (measurableSet_lt ((hx.add hz).add hw)
            (measurable_fst.sub measurable_const))))
  have hrecip : Measurable (fun p : Real × ((Real × Real) × Real) =>
      (p.1 - fourFiveRealLogCoordinate y p.2.1.1 -
        fourFiveRealLogCoordinate y p.2.1.2 -
          fourFiveRealLogCoordinate y p.2.2)⁻¹) :=
    (((measurable_fst.sub hx).sub hz).sub hw).inv
  unfold fourFiveRealMovingSimplexKernelThree
  exact Measurable.ite hactive hrecip measurable_const

/-! ## Measurable fixed-box proxies -/







theorem measurable_fourFiveActivePhysicalProxyOne
    {y B : Nat} (hyB : y <= B) :
    Measurable (fourFiveActivePhysicalProxyOne y B) := by
  have hyB' : (y : Real) <= (B : Real) := by exact_mod_cast hyB
  let box := Set.Ioc (y : Real) (B : Real)
  have hK : Measurable (fun p : Real × Real =>
      fourFiveRealMovingSimplexKernelOne y y
        (fourFiveRealLogCoordinate y p.1) p.2) :=
    (measurable_fourFiveRealMovingSimplexKernelOne_joint y y).comp
      ((measurable_fourFiveRealLogCoordinate y).comp measurable_fst |>.prodMk
        measurable_snd)
  have hjoint : StronglyMeasurable (fun p : Real × Real =>
      fourFiveLogLogLebesgueDensity p.2 *
        fourFiveRealMovingSimplexKernelOne y y
          (fourFiveRealLogCoordinate y p.1) p.2) :=
    ((measurable_fourFiveLogLogLebesgueDensity.comp measurable_snd).mul hK).stronglyMeasurable
  have hparam : StronglyMeasurable (fun t : Real =>
      ∫ x in box, fourFiveLogLogLebesgueDensity x *
        fourFiveRealMovingSimplexKernelOne y y
          (fourFiveRealLogCoordinate y t) x) :=
    hjoint.integral_prod_right'
  change Measurable (fun t : Real =>
    ∫ x in (y : Real)..(B : Real),
      fourFiveLogLogLebesgueDensity x *
        fourFiveRealMovingSimplexKernelOne y y
          (fourFiveRealLogCoordinate y t) x)
  simpa only [intervalIntegral.integral_of_le hyB'] using hparam.measurable

theorem measurable_fourFiveActivePhysicalProxyTwo
    {y B : Nat} (hyB : y <= B) :
    Measurable (fourFiveActivePhysicalProxyTwo y B) := by
  have hyB' : (y : Real) <= (B : Real) := by exact_mod_cast hyB
  let box := Set.Ioc (y : Real) (B : Real)
  have hK : Measurable (fun p : (Real × Real) × Real =>
      fourFiveRealMovingSimplexKernelTwo y y
        (fourFiveRealLogCoordinate y p.1.1) p.1.2 p.2) :=
    (measurable_fourFiveRealMovingSimplexKernelTwo_joint y y).comp
      (((measurable_fourFiveRealLogCoordinate y).comp
        (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hjoint : StronglyMeasurable (fun p : (Real × Real) × Real =>
      fourFiveLogLogLebesgueDensity p.1.2 *
        fourFiveLogLogLebesgueDensity p.2 *
          fourFiveRealMovingSimplexKernelTwo y y
            (fourFiveRealLogCoordinate y p.1.1) p.1.2 p.2) :=
    (((measurable_fourFiveLogLogLebesgueDensity.comp
      (measurable_snd.comp measurable_fst)).mul
        (measurable_fourFiveLogLogLebesgueDensity.comp measurable_snd)).mul
          hK).stronglyMeasurable
  have hinner : StronglyMeasurable (fun p : Real × Real =>
      ∫ z in box, fourFiveLogLogLebesgueDensity p.2 *
        fourFiveLogLogLebesgueDensity z *
          fourFiveRealMovingSimplexKernelTwo y y
            (fourFiveRealLogCoordinate y p.1) p.2 z) :=
    hjoint.integral_prod_right'
  have houter : StronglyMeasurable (fun t : Real =>
      ∫ x in box, ∫ z in box,
        fourFiveLogLogLebesgueDensity x *
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo y y
              (fourFiveRealLogCoordinate y t) x z) :=
    hinner.integral_prod_right'
  change Measurable (fun t : Real =>
    ∫ x in (y : Real)..(B : Real),
      ∫ z in (y : Real)..(B : Real),
        fourFiveLogLogLebesgueDensity x *
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo y y
              (fourFiveRealLogCoordinate y t) x z)
  simpa only [intervalIntegral.integral_of_le hyB'] using houter.measurable

theorem measurable_fourFiveActivePhysicalProxyThree
    {y B : Nat} (hyB : y <= B) :
    Measurable (fourFiveActivePhysicalProxyThree y B) := by
  have hyB' : (y : Real) <= (B : Real) := by exact_mod_cast hyB
  let box := Set.Ioc (y : Real) (B : Real)
  have hK : Measurable (fun p : ((Real × Real) × Real) × Real =>
      fourFiveRealMovingSimplexKernelThree y y
        (fourFiveRealLogCoordinate y p.1.1.1) p.1.1.2 p.1.2 p.2) :=
    (measurable_fourFiveRealMovingSimplexKernelThree_joint y y).comp
      (((measurable_fourFiveRealLogCoordinate y).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hjoint : StronglyMeasurable (fun p : ((Real × Real) × Real) × Real =>
      fourFiveLogLogLebesgueDensity p.1.1.2 *
        fourFiveLogLogLebesgueDensity p.1.2 *
          fourFiveLogLogLebesgueDensity p.2 *
            fourFiveRealMovingSimplexKernelThree y y
              (fourFiveRealLogCoordinate y p.1.1.1) p.1.1.2 p.1.2 p.2) :=
    ((((measurable_fourFiveLogLogLebesgueDensity.comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
        (measurable_fourFiveLogLogLebesgueDensity.comp
          (measurable_snd.comp measurable_fst))).mul
            (measurable_fourFiveLogLogLebesgueDensity.comp measurable_snd)).mul
              hK).stronglyMeasurable
  have hw : StronglyMeasurable (fun p : (Real × Real) × Real =>
      ∫ w in box, fourFiveLogLogLebesgueDensity p.1.2 *
        fourFiveLogLogLebesgueDensity p.2 *
          fourFiveLogLogLebesgueDensity w *
            fourFiveRealMovingSimplexKernelThree y y
              (fourFiveRealLogCoordinate y p.1.1) p.1.2 p.2 w) :=
    hjoint.integral_prod_right'
  have hz : StronglyMeasurable (fun p : Real × Real =>
      ∫ z in box, ∫ w in box,
        fourFiveLogLogLebesgueDensity p.2 *
          fourFiveLogLogLebesgueDensity z *
            fourFiveLogLogLebesgueDensity w *
              fourFiveRealMovingSimplexKernelThree y y
                (fourFiveRealLogCoordinate y p.1) p.2 z w) :=
    hw.integral_prod_right'
  have hx : StronglyMeasurable (fun t : Real =>
      ∫ x in box, ∫ z in box, ∫ w in box,
        fourFiveLogLogLebesgueDensity x *
          fourFiveLogLogLebesgueDensity z *
            fourFiveLogLogLebesgueDensity w *
              fourFiveRealMovingSimplexKernelThree y y
                (fourFiveRealLogCoordinate y t) x z w) :=
    hz.integral_prod_right'
  change Measurable (fun t : Real =>
    ∫ x in (y : Real)..(B : Real),
      ∫ z in (y : Real)..(B : Real),
        ∫ w in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity x *
            fourFiveLogLogLebesgueDensity z *
              fourFiveLogLogLebesgueDensity w *
                fourFiveRealMovingSimplexKernelThree y y
                  (fourFiveRealLogCoordinate y t) x z w)
  simpa only [intervalIntegral.integral_of_le hyB'] using hx.measurable

/-! ## Sampled endpoint functions and uniform finite bounds -/







theorem measurable_fourFiveLebesgueCellEndpointOne
    (y B : Nat) : Measurable (fourFiveLebesgueCellEndpointOne y B) := by
  unfold fourFiveLebesgueCellEndpointOne fourFiveLebesgueCellProductOne
    fourFiveFiniteProductOne fourFiveMovingSimplexKernelOne
  exact Finset.measurable_sum _ fun n _hn => measurable_const.mul
    ((measurable_fourFiveMovingFaceKernel_parameter y y n 0).comp
      (measurable_fourFiveRealLogCoordinate y))

theorem measurable_fourFiveLebesgueCellEndpointTwo
    (y B : Nat) : Measurable (fourFiveLebesgueCellEndpointTwo y B) := by
  unfold fourFiveLebesgueCellEndpointTwo fourFiveLebesgueCellProductTwo
    fourFiveFiniteProductTwo
  exact Finset.measurable_sum _ fun p _hp => measurable_const.mul
    (Finset.measurable_sum _ fun q _hq => measurable_const.mul
      ((measurable_fourFiveMovingSimplexKernelTwo_parameter y y p q).comp
        (measurable_fourFiveRealLogCoordinate y)))

theorem measurable_fourFiveLebesgueCellEndpointThree
    (y B : Nat) : Measurable (fourFiveLebesgueCellEndpointThree y B) := by
  unfold fourFiveLebesgueCellEndpointThree fourFiveLebesgueCellProductThree
    fourFiveFiniteProductThree
  exact Finset.measurable_sum _ fun p _hp => measurable_const.mul
    (Finset.measurable_sum _ fun q _hq => measurable_const.mul
      (Finset.measurable_sum _ fun r _hr => measurable_const.mul
        ((measurable_fourFiveMovingSimplexKernelThree_parameter y y p q r).comp
          (measurable_fourFiveRealLogCoordinate y))))

private theorem abs_fourFiveFiniteProductOne_le_mass
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι -> Real) (K : ι -> Real)
    (hK : ∀ i ∈ S, |K i| <= 1) :
    |fourFiveFiniteProductOne S w K| <= ∑ i ∈ S, |w i| := by
  unfold fourFiveFiniteProductOne
  calc
    |∑ i ∈ S, w i * K i| <= ∑ i ∈ S, |w i * K i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ i ∈ S, |w i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      calc
        |w i| * |K i| <= |w i| * 1 :=
          mul_le_mul_of_nonneg_left (hK i hi) (abs_nonneg _)
        _ = |w i| := mul_one _

private theorem abs_fourFiveFiniteProductTwo_le_mass_sq
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι -> Real) (K : ι -> ι -> Real)
    (hK : ∀ i ∈ S, ∀ j ∈ S, |K i j| <= 1) :
    |fourFiveFiniteProductTwo S w K| <= (∑ i ∈ S, |w i|) ^ 2 := by
  unfold fourFiveFiniteProductTwo
  calc
    |∑ i ∈ S, w i * (∑ j ∈ S, w j * K i j)| <=
        ∑ i ∈ S, |w i * (∑ j ∈ S, w j * K i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ i ∈ S, |w i| * (∑ j ∈ S, |w j|) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_fourFiveFiniteProductOne_le_mass S w (K i)
          (fun j hj => hK i hi j hj)) (abs_nonneg _)
    _ = (∑ i ∈ S, |w i|) ^ 2 := by
      rw [← Finset.sum_mul]
      ring

private theorem abs_fourFiveFiniteProductThree_le_mass_cu
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι -> Real) (K : ι -> ι -> ι -> Real)
    (hK : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      |K i j k| <= 1) :
    |fourFiveFiniteProductThree S w K| <= (∑ i ∈ S, |w i|) ^ 3 := by
  unfold fourFiveFiniteProductThree
  calc
    |∑ i ∈ S, w i *
        (∑ j ∈ S, w j * (∑ k ∈ S, w k * K i j k))| <=
        ∑ i ∈ S, |w i *
          (∑ j ∈ S, w j * (∑ k ∈ S, w k * K i j k))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ i ∈ S, |w i| * (∑ j ∈ S, |w j|) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_fourFiveFiniteProductTwo_le_mass_sq S w (K i)
          (fun j hj k hk => hK i hi j hj k hk)) (abs_nonneg _)
    _ = (∑ i ∈ S, |w i|) ^ 3 := by
      rw [← Finset.sum_mul]
      ring

theorem abs_fourFiveLebesgueCellEndpointOne_le_mass
    (y B : Nat) (t : Real) :
    |fourFiveLebesgueCellEndpointOne y B t| <=
      ∑ n ∈ Finset.Ioc y B, |fourFiveLogLogLebesgueCellAtom n| := by
  unfold fourFiveLebesgueCellEndpointOne fourFiveLebesgueCellProductOne
  apply abs_fourFiveFiniteProductOne_le_mass
  intro n _hn
  have h := fourFiveRealMovingFaceKernel_nonneg_le_one
    (A := y) (y := y) (u := fourFiveRealLogCoordinate y t)
    (c := 0) (x := (n : Real))
  rw [fourFiveRealMovingFaceKernel_natCast] at h
  unfold fourFiveMovingSimplexKernelOne
  rw [abs_of_nonneg h.1]
  exact h.2

theorem abs_fourFiveLebesgueCellEndpointTwo_le_mass_sq
    (y B : Nat) (t : Real) :
    |fourFiveLebesgueCellEndpointTwo y B t| <=
      (∑ n ∈ Finset.Ioc y B, |fourFiveLogLogLebesgueCellAtom n|) ^ 2 := by
  unfold fourFiveLebesgueCellEndpointTwo fourFiveLebesgueCellProductTwo
  apply abs_fourFiveFiniteProductTwo_le_mass_sq
  intro p hp q hq
  have h := fourFiveRealMovingSimplexKernelTwo_nonneg_le_one
    (A := y) (y := y) (u := fourFiveRealLogCoordinate y t)
    (x := (p : Real)) (z := (q : Real))
  rw [fourFiveRealMovingSimplexKernelTwo_natCast hp hq] at h
  rw [abs_of_nonneg h.1]
  exact h.2

theorem abs_fourFiveLebesgueCellEndpointThree_le_mass_cu
    (y B : Nat) (t : Real) :
    |fourFiveLebesgueCellEndpointThree y B t| <=
      (∑ n ∈ Finset.Ioc y B, |fourFiveLogLogLebesgueCellAtom n|) ^ 3 := by
  unfold fourFiveLebesgueCellEndpointThree fourFiveLebesgueCellProductThree
  apply abs_fourFiveFiniteProductThree_le_mass_cu
  intro p hp q hq r hr
  have h := fourFiveRealMovingSimplexKernelThree_nonneg_le_one
    (A := y) (y := y) (u := fourFiveRealLogCoordinate y t)
    (x := (p : Real)) (z := (q : Real)) (w := (r : Real))
  rw [fourFiveRealMovingSimplexKernelThree_natCast hp hq hr] at h
  rw [abs_of_nonneg h.1]
  exact h.2

/-! ## Proxy identities and pointwise quadrature bounds -/

theorem fourFiveActivePhysicalProxyOne_eq_realCellIntegralSum
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) (t : Real) :
    fourFiveActivePhysicalProxyOne y B t =
      fourFiveMovingFaceRealCellIntegralSum y B y
        (fourFiveRealLogCoordinate y t) 0 := by
  rw [fourFiveMovingFaceRealCellIntegralSum_eq_interval hy le_rfl hyB]
  rfl

theorem fourFiveActivePhysicalProxyTwo_eq_iteratedRealCellProduct
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) (t : Real) :
    fourFiveActivePhysicalProxyTwo y B t =
      fourFiveMovingSimplexIteratedRealCellProductTwo y B y
        (fourFiveRealLogCoordinate y t) := by
  rw [fourFiveMovingSimplexIteratedRealCellProductTwo_eq_activePhysical
    hy le_rfl hyB]
  unfold fourFiveActivePhysicalProxyTwo
    fourFiveMovingSimplexActivePhysicalIntegralTwo
  apply intervalIntegral.integral_congr
  intro x _hx
  change
    (∫ z in (y : Real)..(B : Real),
      fourFiveLogLogLebesgueDensity x *
        fourFiveLogLogLebesgueDensity z *
          fourFiveRealMovingSimplexKernelTwo y y
            (fourFiveRealLogCoordinate y t) x z) =
      fourFiveLogLogLebesgueDensity x *
        (∫ z in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo y y
              (fourFiveRealLogCoordinate y t) x z)
  calc
    (∫ z in (y : Real)..(B : Real),
      fourFiveLogLogLebesgueDensity x *
        fourFiveLogLogLebesgueDensity z *
          fourFiveRealMovingSimplexKernelTwo y y
            (fourFiveRealLogCoordinate y t) x z) =
        ∫ z in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity x *
            (fourFiveLogLogLebesgueDensity z *
              fourFiveRealMovingSimplexKernelTwo y y
                (fourFiveRealLogCoordinate y t) x z) := by
      apply intervalIntegral.integral_congr
      intro z _hz
      exact mul_assoc _ _ _
    _ = fourFiveLogLogLebesgueDensity x *
        (∫ z in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity z *
            fourFiveRealMovingSimplexKernelTwo y y
              (fourFiveRealLogCoordinate y t) x z) := by
      rw [intervalIntegral.integral_const_mul]

theorem fourFiveActivePhysicalProxyThree_eq_iteratedRealCellProduct
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) (t : Real) :
    fourFiveActivePhysicalProxyThree y B t =
      fourFiveMovingSimplexIteratedRealCellProductThree y B y
        (fourFiveRealLogCoordinate y t) := by
  rw [fourFiveMovingSimplexIteratedRealCellProductThree_eq_activePhysical
    hy le_rfl hyB]
  unfold fourFiveActivePhysicalProxyThree
    fourFiveMovingSimplexActivePhysicalIntegralThree
  apply intervalIntegral.integral_congr
  intro x _hx
  change
    (∫ z in (y : Real)..(B : Real),
      ∫ w in (y : Real)..(B : Real),
        fourFiveLogLogLebesgueDensity x *
          fourFiveLogLogLebesgueDensity z *
            fourFiveLogLogLebesgueDensity w *
              fourFiveRealMovingSimplexKernelThree y y
                (fourFiveRealLogCoordinate y t) x z w) =
      fourFiveLogLogLebesgueDensity x *
        (∫ z in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity z *
            (∫ w in (y : Real)..(B : Real),
              fourFiveLogLogLebesgueDensity w *
                fourFiveRealMovingSimplexKernelThree y y
                  (fourFiveRealLogCoordinate y t) x z w))
  calc
    (∫ z in (y : Real)..(B : Real),
      ∫ w in (y : Real)..(B : Real),
        fourFiveLogLogLebesgueDensity x *
          fourFiveLogLogLebesgueDensity z *
            fourFiveLogLogLebesgueDensity w *
              fourFiveRealMovingSimplexKernelThree y y
                (fourFiveRealLogCoordinate y t) x z w) =
        ∫ z in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity x *
            (fourFiveLogLogLebesgueDensity z *
              (∫ w in (y : Real)..(B : Real),
                fourFiveLogLogLebesgueDensity w *
                  fourFiveRealMovingSimplexKernelThree y y
                    (fourFiveRealLogCoordinate y t) x z w)) := by
      apply intervalIntegral.integral_congr
      intro z _hz
      calc
        (∫ w in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity x *
            fourFiveLogLogLebesgueDensity z *
              fourFiveLogLogLebesgueDensity w *
                fourFiveRealMovingSimplexKernelThree y y
                  (fourFiveRealLogCoordinate y t) x z w) =
            (fourFiveLogLogLebesgueDensity x *
              fourFiveLogLogLebesgueDensity z) *
              (∫ w in (y : Real)..(B : Real),
                fourFiveLogLogLebesgueDensity w *
                  fourFiveRealMovingSimplexKernelThree y y
                    (fourFiveRealLogCoordinate y t) x z w) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro w _hw
          ring
        _ = fourFiveLogLogLebesgueDensity x *
            (fourFiveLogLogLebesgueDensity z *
              (∫ w in (y : Real)..(B : Real),
                fourFiveLogLogLebesgueDensity w *
                  fourFiveRealMovingSimplexKernelThree y y
                    (fourFiveRealLogCoordinate y t) x z w)) := by
          rw [mul_assoc]
    _ = fourFiveLogLogLebesgueDensity x *
        (∫ z in (y : Real)..(B : Real),
          fourFiveLogLogLebesgueDensity z *
            (∫ w in (y : Real)..(B : Real),
              fourFiveLogLogLebesgueDensity w *
                fourFiveRealMovingSimplexKernelThree y y
                  (fourFiveRealLogCoordinate y t) x z w)) := by
      rw [intervalIntegral.integral_const_mul]

theorem fourFiveActivePhysicalProxyOne_eq_logarithmicKernel
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) {t : Real}
    (htB : fourFiveRealLogCoordinate y t <=
      fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveActivePhysicalProxyOne y B t =
      fourFiveLogarithmicMovingSimplexKernel 1
        (fourFiveRealLogCoordinate y t) := by
  rw [fourFiveActivePhysicalProxyOne_eq_realCellIntegralSum hy hyB,
    fourFiveMovingFaceRealCellIntegralSum_eq_logarithmicKernel hy hyB htB]

theorem fourFiveActivePhysicalProxyTwo_eq_logarithmicKernel
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) {t : Real}
    (htB : fourFiveRealLogCoordinate y t <=
      fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveActivePhysicalProxyTwo y B t =
      fourFiveLogarithmicMovingSimplexKernel 2
        (fourFiveRealLogCoordinate y t) := by
  rw [fourFiveActivePhysicalProxyTwo_eq_iteratedRealCellProduct hy hyB,
    fourFiveMovingSimplexIteratedRealCellProductTwo_eq_logarithmicKernel
      hy hyB htB]

theorem fourFiveActivePhysicalProxyThree_eq_logarithmicKernel
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) {t : Real}
    (htB : fourFiveRealLogCoordinate y t <=
      fourFiveRealLogCoordinate y (B : Real)) :
    fourFiveActivePhysicalProxyThree y B t =
      fourFiveLogarithmicMovingSimplexKernel 3
        (fourFiveRealLogCoordinate y t) := by
  rw [fourFiveActivePhysicalProxyThree_eq_iteratedRealCellProduct hy hyB,
    fourFiveMovingSimplexIteratedRealCellProductThree_eq_logarithmicKernel
      hy hyB htB]

theorem abs_fourFiveLebesgueCellEndpointOne_sub_proxy_le
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) (t : Real) :
    |fourFiveLebesgueCellEndpointOne y B t -
        fourFiveActivePhysicalProxyOne y B t| <=
      2 * fourFiveLogLogCellMeshBound y := by
  rw [fourFiveActivePhysicalProxyOne_eq_realCellIntegralSum hy hyB]
  exact abs_fourFiveMovingFaceRightEndpointCellSum_sub_real_le
    hy le_rfl hyB

theorem abs_fourFiveLebesgueCellEndpointTwo_sub_proxy_le
    {y B : Nat} {M : Real} (hy : 2 <= y) (hyB : y <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) (t : Real) :
    |fourFiveLebesgueCellEndpointTwo y B t -
        fourFiveActivePhysicalProxyTwo y B t| <=
      4 * fourFiveLogLogCellMeshBound y * M := by
  rw [fourFiveActivePhysicalProxyTwo_eq_iteratedRealCellProduct hy hyB]
  exact abs_fourFiveMovingSimplexRightEndpointProductTwo_sub_iterated_le
    hy le_rfl hyB hmass

theorem abs_fourFiveLebesgueCellEndpointThree_sub_proxy_le
    {y B : Nat} {M : Real} (hy : 2 <= y) (hyB : y <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) (t : Real) :
    |fourFiveLebesgueCellEndpointThree y B t -
        fourFiveActivePhysicalProxyThree y B t| <=
      6 * fourFiveLogLogCellMeshBound y * M ^ 2 := by
  rw [fourFiveActivePhysicalProxyThree_eq_iteratedRealCellProduct hy hyB]
  exact abs_fourFiveMovingSimplexRightEndpointProductThree_sub_iterated_le
    hy le_rfl hyB hmass

/-! ## Outer interval integrability -/

private theorem intervalIntegrable_of_measurable_of_abs_le_const
    {F : Real -> Real} {a b C : Real}
    (hF : Measurable F) (hbound : ∀ t ∈ Set.uIcc a b, |F t| <= C) :
    IntervalIntegrable F volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
  · exact hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    simpa only [Real.norm_eq_abs] using hbound t (Set.uIoc_subset_uIcc ht)

theorem intervalIntegrable_fourFiveLebesgueCellEndpointOne
    (y B : Nat) (a b : Real) :
    IntervalIntegrable (fourFiveLebesgueCellEndpointOne y B) volume a b := by
  apply intervalIntegrable_of_measurable_of_abs_le_const
    (measurable_fourFiveLebesgueCellEndpointOne y B)
  intro t _ht
  exact abs_fourFiveLebesgueCellEndpointOne_le_mass y B t

theorem intervalIntegrable_fourFiveLebesgueCellEndpointTwo
    (y B : Nat) (a b : Real) :
    IntervalIntegrable (fourFiveLebesgueCellEndpointTwo y B) volume a b := by
  apply intervalIntegrable_of_measurable_of_abs_le_const
    (measurable_fourFiveLebesgueCellEndpointTwo y B)
  intro t _ht
  exact abs_fourFiveLebesgueCellEndpointTwo_le_mass_sq y B t

theorem intervalIntegrable_fourFiveLebesgueCellEndpointThree
    (y B : Nat) (a b : Real) :
    IntervalIntegrable (fourFiveLebesgueCellEndpointThree y B) volume a b := by
  apply intervalIntegrable_of_measurable_of_abs_le_const
    (measurable_fourFiveLebesgueCellEndpointThree y B)
  intro t _ht
  exact abs_fourFiveLebesgueCellEndpointThree_le_mass_cu y B t

theorem intervalIntegrable_fourFiveActivePhysicalProxyOne
    {y B : Nat} (hy : 2 <= y) (hyB : y <= B) (a b : Real) :
    IntervalIntegrable (fourFiveActivePhysicalProxyOne y B) volume a b := by
  let W := ∑ n ∈ Finset.Ioc y B, |fourFiveLogLogLebesgueCellAtom n|
  let C := 2 * fourFiveLogLogCellMeshBound y
  apply intervalIntegrable_of_measurable_of_abs_le_const
    (measurable_fourFiveActivePhysicalProxyOne hyB)
  intro t _ht
  calc
    |fourFiveActivePhysicalProxyOne y B t| =
        |fourFiveLebesgueCellEndpointOne y B t +
          (fourFiveActivePhysicalProxyOne y B t -
            fourFiveLebesgueCellEndpointOne y B t)| := by ring_nf
    _ <= |fourFiveLebesgueCellEndpointOne y B t| +
        |fourFiveActivePhysicalProxyOne y B t -
          fourFiveLebesgueCellEndpointOne y B t| := abs_add_le _ _
    _ = |fourFiveLebesgueCellEndpointOne y B t| +
        |fourFiveLebesgueCellEndpointOne y B t -
          fourFiveActivePhysicalProxyOne y B t| := by rw [abs_sub_comm]
    _ <= W + C := add_le_add
      (abs_fourFiveLebesgueCellEndpointOne_le_mass y B t)
      (abs_fourFiveLebesgueCellEndpointOne_sub_proxy_le hy hyB t)

theorem intervalIntegrable_fourFiveActivePhysicalProxyTwo
    {y B : Nat} {M : Real} (hy : 2 <= y) (hyB : y <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M)
    (a b : Real) :
    IntervalIntegrable (fourFiveActivePhysicalProxyTwo y B) volume a b := by
  let W := ∑ n ∈ Finset.Ioc y B, |fourFiveLogLogLebesgueCellAtom n|
  let C := 4 * fourFiveLogLogCellMeshBound y * M
  apply intervalIntegrable_of_measurable_of_abs_le_const
    (measurable_fourFiveActivePhysicalProxyTwo hyB)
  intro t _ht
  calc
    |fourFiveActivePhysicalProxyTwo y B t| =
        |fourFiveLebesgueCellEndpointTwo y B t +
          (fourFiveActivePhysicalProxyTwo y B t -
            fourFiveLebesgueCellEndpointTwo y B t)| := by ring_nf
    _ <= |fourFiveLebesgueCellEndpointTwo y B t| +
        |fourFiveActivePhysicalProxyTwo y B t -
          fourFiveLebesgueCellEndpointTwo y B t| := abs_add_le _ _
    _ = |fourFiveLebesgueCellEndpointTwo y B t| +
        |fourFiveLebesgueCellEndpointTwo y B t -
          fourFiveActivePhysicalProxyTwo y B t| := by rw [abs_sub_comm]
    _ <= W ^ 2 + C := add_le_add
      (abs_fourFiveLebesgueCellEndpointTwo_le_mass_sq y B t)
      (abs_fourFiveLebesgueCellEndpointTwo_sub_proxy_le hy hyB hmass t)

theorem intervalIntegrable_fourFiveActivePhysicalProxyThree
    {y B : Nat} {M : Real} (hy : 2 <= y) (hyB : y <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M)
    (a b : Real) :
    IntervalIntegrable (fourFiveActivePhysicalProxyThree y B) volume a b := by
  let W := ∑ n ∈ Finset.Ioc y B, |fourFiveLogLogLebesgueCellAtom n|
  let C := 6 * fourFiveLogLogCellMeshBound y * M ^ 2
  apply intervalIntegrable_of_measurable_of_abs_le_const
    (measurable_fourFiveActivePhysicalProxyThree hyB)
  intro t _ht
  calc
    |fourFiveActivePhysicalProxyThree y B t| =
        |fourFiveLebesgueCellEndpointThree y B t +
          (fourFiveActivePhysicalProxyThree y B t -
            fourFiveLebesgueCellEndpointThree y B t)| := by ring_nf
    _ <= |fourFiveLebesgueCellEndpointThree y B t| +
        |fourFiveActivePhysicalProxyThree y B t -
          fourFiveLebesgueCellEndpointThree y B t| := abs_add_le _ _
    _ = |fourFiveLebesgueCellEndpointThree y B t| +
        |fourFiveLebesgueCellEndpointThree y B t -
          fourFiveActivePhysicalProxyThree y B t| := by rw [abs_sub_comm]
    _ <= W ^ 3 + C := add_le_add
      (abs_fourFiveLebesgueCellEndpointThree_le_mass_cu y B t)
      (abs_fourFiveLebesgueCellEndpointThree_sub_proxy_le hy hyB hmass t)

private theorem fourFiveRealLogCoordinate_le_at_outer_point
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    {t : Real} (ht : t ∈ Set.uIcc (A : Real) (B : Real)) :
    fourFiveRealLogCoordinate y t <=
      fourFiveRealLogCoordinate y (B : Real) := by
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have ht' : t ∈ Set.Icc (A : Real) (B : Real) := by
    simpa [Set.uIcc_of_le hAB'] using ht
  have hypos : (0 : Real) < (y : Real) := by
    exact_mod_cast (show 0 < y by omega)
  have hyA' : (y : Real) <= (A : Real) := by exact_mod_cast hyA
  exact fourFiveRealLogCoordinate_mono hy
    (hypos.trans_le (hyA'.trans ht'.1)) ht'.2

theorem intervalIntegrable_fourFiveLogarithmicMovingSimplexKernel_one_outer
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    IntervalIntegrable
      (fun t => fourFiveLogarithmicMovingSimplexKernel 1
        (fourFiveRealLogCoordinate y t)) volume (A : Real) (B : Real) := by
  have hproxy := intervalIntegrable_fourFiveActivePhysicalProxyOne
    hy (hyA.trans hAB) (A : Real) (B : Real)
  apply hproxy.congr
  intro t ht
  exact fourFiveActivePhysicalProxyOne_eq_logarithmicKernel
    hy (hyA.trans hAB)
      (fourFiveRealLogCoordinate_le_at_outer_point hy hyA hAB
        (Set.uIoc_subset_uIcc ht))

theorem intervalIntegrable_fourFiveLogarithmicMovingSimplexKernel_two_outer
    {y A B : Nat} {M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    IntervalIntegrable
      (fun t => fourFiveLogarithmicMovingSimplexKernel 2
        (fourFiveRealLogCoordinate y t)) volume (A : Real) (B : Real) := by
  have hproxy := intervalIntegrable_fourFiveActivePhysicalProxyTwo
    hy (hyA.trans hAB) hmass (A : Real) (B : Real)
  apply hproxy.congr
  intro t ht
  exact fourFiveActivePhysicalProxyTwo_eq_logarithmicKernel
    hy (hyA.trans hAB)
      (fourFiveRealLogCoordinate_le_at_outer_point hy hyA hAB
        (Set.uIoc_subset_uIcc ht))

theorem intervalIntegrable_fourFiveLogarithmicMovingSimplexKernel_three_outer
    {y A B : Nat} {M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    IntervalIntegrable
      (fun t => fourFiveLogarithmicMovingSimplexKernel 3
        (fourFiveRealLogCoordinate y t)) volume (A : Real) (B : Real) := by
  have hproxy := intervalIntegrable_fourFiveActivePhysicalProxyThree
    hy (hyA.trans hAB) hmass (A : Real) (B : Real)
  apply hproxy.congr
  intro t ht
  exact fourFiveActivePhysicalProxyThree_eq_logarithmicKernel
    hy (hyA.trans hAB)
      (fourFiveRealLogCoordinate_le_at_outer_point hy hyA hAB
        (Set.uIoc_subset_uIcc ht))

/-! ## Explicit outer residual bounds -/

private theorem abs_scaled_intervalIntegral_sub_le
    {F G : Real -> Real} {a b c C : Real}
    (hab : a <= b) (hc : 0 <= c)
    (hF : IntervalIntegrable F volume a b)
    (hG : IntervalIntegrable G volume a b)
    (hdiff : ∀ t ∈ Set.uIcc a b, |F t - G t| <= C) :
    |c * (∫ t in a..b, F t) - c * (∫ t in a..b, G t)| <=
      c * (b - a) * C := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => F t - G t)
    (fun t ht => by
      simpa only [Real.norm_eq_abs] using
        hdiff t (Set.uIoc_subset_uIcc ht))
  have habs : |∫ t in a..b, F t - G t| <= C * |b - a| := by
    simpa only [Real.norm_eq_abs] using hnorm
  rw [← mul_sub, ← intervalIntegral.integral_sub hF hG,
    abs_mul, abs_of_nonneg hc]
  calc
    c * |∫ t in a..b, F t - G t| <= c * (C * |b - a|) :=
      mul_le_mul_of_nonneg_left habs hc
    _ = c * (b - a) * C := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      ring



theorem fourFiveLebesgueCellAggregationError_one_le
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveLebesgueCellAggregationError 1 y A B <=
      (1 / Real.log (y : Real)) * ((B : Real) - (A : Real)) *
        (2 * fourFiveLogLogCellMeshBound y) := by
  let F := fourFiveLebesgueCellEndpointOne y B
  let G : Real -> Real := fun t =>
    fourFiveLogarithmicMovingSimplexKernel 1
      (fourFiveRealLogCoordinate y t)
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hc : 0 <= 1 / Real.log (y : Real) :=
    one_div_nonneg.mpr
      (Real.log_pos (by exact_mod_cast (show 1 < y by omega))).le
  have hF : IntervalIntegrable F volume (A : Real) (B : Real) :=
    intervalIntegrable_fourFiveLebesgueCellEndpointOne y B _ _
  have hG : IntervalIntegrable G volume (A : Real) (B : Real) :=
    intervalIntegrable_fourFiveLogarithmicMovingSimplexKernel_one_outer
      hy hyA hAB
  have hdiff : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      |F t - G t| <= 2 * fourFiveLogLogCellMeshBound y := by
    intro t ht
    have htB := fourFiveRealLogCoordinate_le_at_outer_point hy hyA hAB ht
    change
      |fourFiveLebesgueCellEndpointOne y B t -
          fourFiveLogarithmicMovingSimplexKernel 1
            (fourFiveRealLogCoordinate y t)| <=
        2 * fourFiveLogLogCellMeshBound y
    rw [← fourFiveActivePhysicalProxyOne_eq_logarithmicKernel
      hy (hyA.trans hAB) htB]
    exact abs_fourFiveLebesgueCellEndpointOne_sub_proxy_le
      hy (hyA.trans hAB) t
  unfold fourFiveLebesgueCellAggregationError
    fourFivePhysicalLebesgueCellLayer fourFivePhysicalMovingSimplexLayer
  change |(1 / Real.log (y : Real)) * (∫ t in (A : Real)..(B : Real), F t) -
      (1 / Real.log (y : Real)) * (∫ t in (A : Real)..(B : Real), G t)| <= _
  exact abs_scaled_intervalIntegral_sub_le hAB' hc hF hG hdiff

theorem fourFiveLebesgueCellAggregationError_two_le
    {y A B : Nat} {M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    fourFiveLebesgueCellAggregationError 2 y A B <=
      (1 / Real.log (y : Real)) * ((B : Real) - (A : Real)) *
        (4 * fourFiveLogLogCellMeshBound y * M) := by
  let F := fourFiveLebesgueCellEndpointTwo y B
  let G : Real -> Real := fun t =>
    fourFiveLogarithmicMovingSimplexKernel 2
      (fourFiveRealLogCoordinate y t)
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hc : 0 <= 1 / Real.log (y : Real) :=
    one_div_nonneg.mpr
      (Real.log_pos (by exact_mod_cast (show 1 < y by omega))).le
  have hF : IntervalIntegrable F volume (A : Real) (B : Real) :=
    intervalIntegrable_fourFiveLebesgueCellEndpointTwo y B _ _
  have hG : IntervalIntegrable G volume (A : Real) (B : Real) :=
    intervalIntegrable_fourFiveLogarithmicMovingSimplexKernel_two_outer
      hy hyA hAB hmass
  have hdiff : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      |F t - G t| <= 4 * fourFiveLogLogCellMeshBound y * M := by
    intro t ht
    have htB := fourFiveRealLogCoordinate_le_at_outer_point hy hyA hAB ht
    change
      |fourFiveLebesgueCellEndpointTwo y B t -
          fourFiveLogarithmicMovingSimplexKernel 2
            (fourFiveRealLogCoordinate y t)| <=
        4 * fourFiveLogLogCellMeshBound y * M
    rw [← fourFiveActivePhysicalProxyTwo_eq_logarithmicKernel
      hy (hyA.trans hAB) htB]
    exact abs_fourFiveLebesgueCellEndpointTwo_sub_proxy_le
      hy (hyA.trans hAB) hmass t
  unfold fourFiveLebesgueCellAggregationError
    fourFivePhysicalLebesgueCellLayer fourFivePhysicalMovingSimplexLayer
  change |(1 / Real.log (y : Real)) * (∫ t in (A : Real)..(B : Real), F t) -
      (1 / Real.log (y : Real)) * (∫ t in (A : Real)..(B : Real), G t)| <= _
  exact abs_scaled_intervalIntegral_sub_le hAB' hc hF hG hdiff

theorem fourFiveLebesgueCellAggregationError_three_le
    {y A B : Nat} {M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    fourFiveLebesgueCellAggregationError 3 y A B <=
      (1 / Real.log (y : Real)) * ((B : Real) - (A : Real)) *
        (6 * fourFiveLogLogCellMeshBound y * M ^ 2) := by
  let F := fourFiveLebesgueCellEndpointThree y B
  let G : Real -> Real := fun t =>
    fourFiveLogarithmicMovingSimplexKernel 3
      (fourFiveRealLogCoordinate y t)
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hc : 0 <= 1 / Real.log (y : Real) :=
    one_div_nonneg.mpr
      (Real.log_pos (by exact_mod_cast (show 1 < y by omega))).le
  have hF : IntervalIntegrable F volume (A : Real) (B : Real) :=
    intervalIntegrable_fourFiveLebesgueCellEndpointThree y B _ _
  have hG : IntervalIntegrable G volume (A : Real) (B : Real) :=
    intervalIntegrable_fourFiveLogarithmicMovingSimplexKernel_three_outer
      hy hyA hAB hmass
  have hdiff : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      |F t - G t| <= 6 * fourFiveLogLogCellMeshBound y * M ^ 2 := by
    intro t ht
    have htB := fourFiveRealLogCoordinate_le_at_outer_point hy hyA hAB ht
    change
      |fourFiveLebesgueCellEndpointThree y B t -
          fourFiveLogarithmicMovingSimplexKernel 3
            (fourFiveRealLogCoordinate y t)| <=
        6 * fourFiveLogLogCellMeshBound y * M ^ 2
    rw [← fourFiveActivePhysicalProxyThree_eq_logarithmicKernel
      hy (hyA.trans hAB) htB]
    exact abs_fourFiveLebesgueCellEndpointThree_sub_proxy_le
      hy (hyA.trans hAB) hmass t
  unfold fourFiveLebesgueCellAggregationError
    fourFivePhysicalLebesgueCellLayer fourFivePhysicalMovingSimplexLayer
  change |(1 / Real.log (y : Real)) * (∫ t in (A : Real)..(B : Real), F t) -
      (1 / Real.log (y : Real)) * (∫ t in (A : Real)..(B : Real), G t)| <= _
  exact abs_scaled_intervalIntegral_sub_le hAB' hc hF hG hdiff

theorem fourFiveLebesgueCellAggregationError_le_budget
    {m y A B : Nat} {M : Real}
    (hm : m <= 3) (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hmass : (∑ n ∈ Finset.Ioc y B,
      |fourFiveLogLogLebesgueCellAtom n|) <= M) :
    fourFiveLebesgueCellAggregationError m y A B <=
      fourFiveLebesgueCellAggregationBudget m y A B M := by
  interval_cases m
  · simp [fourFiveLebesgueCellAggregationError_zero,
      fourFiveLebesgueCellAggregationBudget]
  · simpa [fourFiveLebesgueCellAggregationBudget] using
      fourFiveLebesgueCellAggregationError_one_le hy hyA hAB
  · simpa [fourFiveLebesgueCellAggregationBudget] using
      fourFiveLebesgueCellAggregationError_two_le hy hyA hAB hmass
  · simpa [fourFiveLebesgueCellAggregationBudget] using
      fourFiveLebesgueCellAggregationError_three_le hy hyA hAB hmass

/-! ## Substitution into the layer and ordered-mixture ledgers -/















end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveRealCommonDomainIdentification -/
section


/-!
# Exact common physical domain for the real last-prime endpoint

For a fixed prime prefix `q`, put `Q = prod_i q_i`.  The exact real
last-prime substitution has physical interval

`(max (Q*y) A, B]`.

This file rewrites that interval as the common outer interval `(A,B]`, with
the literal support cutoff `Q*y < t`.  The logarithmic identity

`log (t / Q) = log y * (log_y t - sum_i log_y q_i)`

then identifies the prefix summand with the moving-simplex kernel.  Finally,
finite prefix sums are commuted with the outer integral and, in dimensions
one, two, and three, the `Fin m` prefix sum is expanded into the nested
finite products already used by the product-measure telescope.
-/

open scoped BigOperators
open Set

noncomputable section

namespace Erdos390.WholePaper.BankPaperRealization

open MeasureTheory

/-! ## A fixed-domain cutoff for one prefix -/



private theorem intervalIntegrable_of_measurable_of_abs_le_const_commonDomain
    {F : Real -> Real} {a b C : Real}
    (hF : Measurable F) (hbound : ∀ t ∈ Set.uIcc a b, |F t| <= C) :
    IntervalIntegrable F volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
  · exact hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    simpa only [Real.norm_eq_abs] using hbound t (Set.uIoc_subset_uIcc ht)

private theorem measurable_fourFiveRealPrefixCutoffKernel
    (Q : Real) (y : Nat) :
    Measurable (fourFiveRealPrefixCutoffKernel Q y) := by
  have hactive : MeasurableSet {t : Real | Q * (y : Real) < t} :=
    measurableSet_lt measurable_const measurable_id
  have hquot : Measurable (fun t : Real => t / Q) :=
    measurable_id.div_const Q
  have hkernel : Measurable (fun t : Real => 1 / Real.log (t / Q)) :=
    measurable_const.div (Real.measurable_log.comp hquot)
  unfold fourFiveRealPrefixCutoffKernel
  exact Measurable.ite hactive hkernel measurable_const

private theorem abs_fourFiveRealPrefixCutoffKernel_le
    {Q : Real} {y : Nat} (hQ : 0 < Q) (hy : 2 <= y) (t : Real) :
    |fourFiveRealPrefixCutoffKernel Q y t| <=
      1 / Real.log (y : Real) := by
  have hy1 : (1 : Real) < (y : Real) := by
    exact_mod_cast (show 1 < y by omega)
  have hlogy : 0 < Real.log (y : Real) := Real.log_pos hy1
  unfold fourFiveRealPrefixCutoffKernel
  split_ifs with ht
  · have hyquot : (y : Real) < t / Q := by
      exact (lt_div_iff₀ hQ).2 (by simpa [mul_comm] using ht)
    have hlogquot : Real.log (y : Real) < Real.log (t / Q) :=
      Real.log_lt_log (by positivity) hyquot
    have hquotpos : 0 < Real.log (t / Q) := hlogy.trans hlogquot
    rw [abs_of_pos (one_div_pos.mpr hquotpos)]
    exact one_div_le_one_div_of_le hlogy hlogquot.le
  · rw [abs_zero]
    exact one_div_nonneg.mpr hlogy.le

private theorem intervalIntegrable_fourFiveRealPrefixCutoffKernel
    {Q : Real} {y A B : Nat} (hQ : 0 < Q) (hy : 2 <= y) :
    IntervalIntegrable (fourFiveRealPrefixCutoffKernel Q y)
      volume (A : Real) (B : Real) := by
  apply intervalIntegrable_of_measurable_of_abs_le_const_commonDomain
    (measurable_fourFiveRealPrefixCutoffKernel Q y)
  intro t _ht
  exact abs_fourFiveRealPrefixCutoffKernel_le hQ hy t





/-! ## Logarithmic cancellation inside one prefix summand -/





private theorem fourFiveRealPrefixProduct_inv_eq_prod_inv
    {m : Nat} (q : Fin m -> Nat) :
    (fourFiveRealPrefixProduct q)⁻¹ =
      ∏ i, ((q i : Nat) : Real)⁻¹ := by
  unfold fourFiveRealPrefixProduct
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib]

private theorem fourFiveRealPrefixProduct_logCoordinate
    {m y B : Nat} {q : Fin m -> Nat}
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B) :
    Real.log (fourFiveRealPrefixProduct q) / Real.log (y : Real) =
      ∑ i, fourFiveLogCoordinate y (q i) := by
  have hqi : ∀ i : Fin m, ((q i : Nat) : Real) ≠ 0 := by
    intro i
    exact_mod_cast (mem_fourFiveOrderedPrimePrefixSet.mp hq i).2.2.ne_zero
  unfold fourFiveRealPrefixProduct fourFiveLogCoordinate
  rw [Nat.cast_prod, Real.log_prod]
  · exact Finset.sum_div (Finset.univ : Finset (Fin m))
      (fun i => Real.log ((q i : Nat) : Real)) (Real.log (y : Real))
  · intro i _hi
    exact hqi i

private theorem fourFiveRealPrefix_support_iff
    {m y B : Nat} {q : Fin m -> Nat}
    (hy : 2 <= y) (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B)
    {t : Real} (ht : 0 < t) :
    fourFiveRealPrefixProduct q * (y : Real) < t ↔
      (∑ i, fourFiveLogCoordinate y (q i)) <
        fourFiveRealLogCoordinate y t - 1 := by
  have hQ : 0 < fourFiveRealPrefixProduct q :=
    fourFiveRealPrefixProduct_pos hq
  have hypos : (0 : Real) < (y : Real) := by positivity
  have hyne : (y : Real) ≠ 0 := hypos.ne'
  have hlogy : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hcoord := fourFiveRealPrefixProduct_logCoordinate hq
  rw [← hcoord, lt_sub_iff_add_lt]
  constructor
  · intro hprod
    have hlogprod :
        Real.log (fourFiveRealPrefixProduct q * (y : Real)) <
          Real.log t :=
      Real.log_lt_log (mul_pos hQ hypos) hprod
    rw [Real.log_mul hQ.ne' hyne] at hlogprod
    have hdiv := (div_lt_div_iff_of_pos_right hlogy).2 hlogprod
    simpa [fourFiveRealLogCoordinate, add_div, hlogy.ne'] using hdiv
  · intro hcoordlt
    have hdiv :
        (Real.log (fourFiveRealPrefixProduct q) + Real.log (y : Real)) /
            Real.log (y : Real) <
          Real.log t / Real.log (y : Real) := by
      simpa [fourFiveRealLogCoordinate, add_div, hlogy.ne'] using hcoordlt
    have hlogprod := (div_lt_div_iff_of_pos_right hlogy).1 hdiv
    apply (Real.log_lt_log_iff (mul_pos hQ hypos) ht).1
    rw [Real.log_mul hQ.ne' hyne]
    exact hlogprod

private theorem fourFiveRealPrefix_log_div
    {m y B : Nat} {q : Fin m -> Nat}
    (hy : 2 <= y) (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B)
    {t : Real} (ht : 0 < t) :
    Real.log (t / fourFiveRealPrefixProduct q) =
      Real.log (y : Real) *
        (fourFiveRealLogCoordinate y t -
          ∑ i, fourFiveLogCoordinate y (q i)) := by
  have hQ : 0 < fourFiveRealPrefixProduct q :=
    fourFiveRealPrefixProduct_pos hq
  have hlogy : Real.log (y : Real) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < y by omega))).ne'
  have hcoord := fourFiveRealPrefixProduct_logCoordinate hq
  rw [Real.log_div ht.ne' hQ.ne']
  unfold fourFiveRealLogCoordinate
  rw [← hcoord]
  field_simp [hlogy]

private theorem fourFivePrimePrefixMovingTerm_eq_scaledCutoff
    {m y B : Nat} {q : Fin m -> Nat}
    (hy : 2 <= y) (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B)
    {t : Real} (ht : 0 < t) :
    fourFivePrimePrefixMovingTerm q y t =
      Real.log (y : Real) * (fourFiveRealPrefixProduct q)⁻¹ *
        fourFiveRealPrefixCutoffKernel
          (fourFiveRealPrefixProduct q) y t := by
  have hQ : 0 < fourFiveRealPrefixProduct q :=
    fourFiveRealPrefixProduct_pos hq
  have hlogy : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hsupport := fourFiveRealPrefix_support_iff hy hq ht
  have hlogdiv := fourFiveRealPrefix_log_div hy hq ht
  unfold fourFivePrimePrefixMovingTerm fourFiveRealPrefixCutoffKernel
  by_cases hactive :
      fourFiveRealPrefixProduct q * (y : Real) < t
  · have hactiveLog :
        (∑ i, fourFiveLogCoordinate y (q i)) <
          fourFiveRealLogCoordinate y t - 1 :=
      hsupport.mp hactive
    rw [if_pos hactiveLog, if_pos hactive]
    have hden : 0 < fourFiveRealLogCoordinate y t -
        ∑ i, fourFiveLogCoordinate y (q i) := by
      linarith
    rw [← fourFiveRealPrefixProduct_inv_eq_prod_inv, hlogdiv]
    field_simp [hQ.ne', hlogy.ne', hden.ne']
  · have hactiveLog :
        ¬ ((∑ i, fourFiveLogCoordinate y (q i)) <
          fourFiveRealLogCoordinate y t - 1) := by
      intro h
      exact hactive (hsupport.mpr h)
    rw [if_neg hactiveLog, if_neg hactive]
    ring

theorem intervalIntegrable_fourFivePrimePrefixMovingTerm
    {m y A B : Nat} {q : Fin m -> Nat}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B) :
    IntervalIntegrable (fourFivePrimePrefixMovingTerm q y)
      volume (A : Real) (B : Real) := by
  have hQ : 0 < fourFiveRealPrefixProduct q :=
    fourFiveRealPrefixProduct_pos hq
  have hcut := intervalIntegrable_fourFiveRealPrefixCutoffKernel
    (Q := fourFiveRealPrefixProduct q) (A := A) (B := B) hQ hy
  have hscaled :=
    (hcut.const_mul (fourFiveRealPrefixProduct q)⁻¹).const_mul
      (Real.log (y : Real))
  apply hscaled.congr
  intro t ht
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have htIcc : t ∈ Set.Icc (A : Real) (B : Real) := by
    simpa [Set.uIcc_of_le hAB'] using (Set.uIoc_subset_uIcc ht)
  have htpos : 0 < t := by
    have hypos : (0 : Real) < (y : Real) := by positivity
    have hyA' : (y : Real) <= (A : Real) := by exact_mod_cast hyA
    exact hypos.trans_le (hyA'.trans (htIcc.1))
  simpa [mul_assoc] using
    (fourFivePrimePrefixMovingTerm_eq_scaledCutoff hy hq htpos).symm

/-- One prefix summand after the exact real endpoint substitution, now on
the common physical interval and in the moving-simplex normalization. -/
theorem fourFiveLastPrimeRealPhysicalIntegral_eq_prefixMovingTerm
    {m y A B : Nat} {q : Fin m -> Nat}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hq : q ∈ fourFiveOrderedPrimePrefixSet m y B) :
    fourFiveLastPrimeRealPhysicalIntegral q y A B =
      (1 / Real.log (y : Real)) *
        ∫ t in (A : Real)..(B : Real),
          fourFivePrimePrefixMovingTerm q y t := by
  have hQ : fourFiveRealPrefixProduct q ≠ 0 :=
    (fourFiveRealPrefixProduct_pos hq).ne'
  rw [fourFiveLastPrimeRealPhysicalIntegral_eq_cutoffIntegral
    hy hyA hAB hq]
  calc
    (fourFiveRealPrefixProduct q)⁻¹ *
        (∫ t in (A : Real)..(B : Real),
          fourFiveRealPrefixCutoffKernel
            (fourFiveRealPrefixProduct q) y t) =
      ∫ t in (A : Real)..(B : Real),
        (fourFiveRealPrefixProduct q)⁻¹ *
          fourFiveRealPrefixCutoffKernel
            (fourFiveRealPrefixProduct q) y t := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (A : Real)..(B : Real),
        (1 / Real.log (y : Real)) *
          fourFivePrimePrefixMovingTerm q y t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
      have htIcc : t ∈ Set.Icc (A : Real) (B : Real) := by
        simpa [Set.uIcc_of_le hAB'] using ht
      have htpos : 0 < t := by
        have hypos : (0 : Real) < (y : Real) := by positivity
        have hyA' : (y : Real) <= (A : Real) := by exact_mod_cast hyA
        exact hypos.trans_le (hyA'.trans htIcc.1)
      have hterm :=
        fourFivePrimePrefixMovingTerm_eq_scaledCutoff hy hq htpos
      have hlogy : Real.log (y : Real) ≠ 0 :=
        (Real.log_pos
          (by exact_mod_cast (show 1 < y by omega))).ne'
      calc
        (fourFiveRealPrefixProduct q)⁻¹ *
            fourFiveRealPrefixCutoffKernel
              (fourFiveRealPrefixProduct q) y t =
          (1 / Real.log (y : Real)) *
            (Real.log (y : Real) *
              (fourFiveRealPrefixProduct q)⁻¹ *
                fourFiveRealPrefixCutoffKernel
                  (fourFiveRealPrefixProduct q) y t) := by
            field_simp [hlogy]
        _ = (1 / Real.log (y : Real)) *
            fourFivePrimePrefixMovingTerm q y t :=
          congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
            hterm.symm
    _ = (1 / Real.log (y : Real)) *
        ∫ t in (A : Real)..(B : Real),
          fourFivePrimePrefixMovingTerm q y t := by
      rw [intervalIntegral.integral_const_mul]

/-! ## Finite prefix sums in dimensions one, two, and three -/

private theorem sum_piFinset_const_succ
    {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (n : Nat) (S : Finset α) (F : (Fin (n + 1) -> α) -> β) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), F q) =
      ∑ a ∈ S,
        ∑ r ∈ Fintype.piFinset (fun _ : Fin n => S), F (Fin.cons a r) := by
  rw [← Finset.sum_product']
  apply Finset.sum_equiv
    (Fin.consEquiv (fun _ : Fin (n + 1) => α)).symm
  · intro q
    simp only [Fintype.mem_piFinset, Finset.mem_product]
    change
      (∀ i : Fin (n + 1), q i ∈ S) ↔
        q 0 ∈ S ∧ ∀ i : Fin n, q i.succ ∈ S
    exact Fin.forall_iff_succ
  · intro q _hq
    simp

private theorem sum_Ioc_anchoredReciprocal_eq_primeBand
    (y B : Nat) (K : Nat -> Real) :
    (∑ n ∈ Finset.Ioc y B,
        fourFiveAnchoredReciprocalPrimeAtom y n * K n) =
      ∑ n ∈ fourFivePrimeCoordinateBand y B,
        (n : Real)⁻¹ * K n := by
  unfold fourFivePrimeCoordinateBand
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hyn := (Finset.mem_Ioc.mp hn).1
  simp [fourFiveAnchoredReciprocalPrimeAtom,
    fourFiveReciprocalPrimeAtom, hyn, one_div]

private theorem fourFiveActualReciprocalProductOne_eq_primeBand
    (K : Nat -> Real) (y B : Nat) :
    fourFiveActualReciprocalProductOne K y B =
      ∑ p ∈ fourFivePrimeCoordinateBand y B,
        (p : Real)⁻¹ * K p := by
  unfold fourFiveActualReciprocalProductOne fourFiveFiniteProductOne
  exact sum_Ioc_anchoredReciprocal_eq_primeBand y B K

private theorem fourFiveActualReciprocalProductTwo_eq_primeBand
    (K : Nat -> Nat -> Real) (y B : Nat) :
    fourFiveActualReciprocalProductTwo K y B =
      ∑ p ∈ fourFivePrimeCoordinateBand y B, (p : Real)⁻¹ *
        ∑ q ∈ fourFivePrimeCoordinateBand y B, (q : Real)⁻¹ * K p q := by
  unfold fourFiveActualReciprocalProductTwo fourFiveFiniteProductTwo
  calc
    (∑ p ∈ Finset.Ioc y B,
        fourFiveAnchoredReciprocalPrimeAtom y p *
          ∑ q ∈ Finset.Ioc y B,
            fourFiveAnchoredReciprocalPrimeAtom y q * K p q) =
      ∑ p ∈ Finset.Ioc y B,
        fourFiveAnchoredReciprocalPrimeAtom y p *
          ∑ q ∈ fourFivePrimeCoordinateBand y B,
            (q : Real)⁻¹ * K p q := by
      apply Finset.sum_congr rfl
      intro p _hp
      rw [sum_Ioc_anchoredReciprocal_eq_primeBand]
    _ = ∑ p ∈ fourFivePrimeCoordinateBand y B, (p : Real)⁻¹ *
        ∑ q ∈ fourFivePrimeCoordinateBand y B,
          (q : Real)⁻¹ * K p q :=
      sum_Ioc_anchoredReciprocal_eq_primeBand y B _

private theorem fourFiveActualReciprocalProductThree_eq_primeBand
    (K : Nat -> Nat -> Nat -> Real) (y B : Nat) :
    fourFiveActualReciprocalProductThree K y B =
      ∑ p ∈ fourFivePrimeCoordinateBand y B, (p : Real)⁻¹ *
        ∑ q ∈ fourFivePrimeCoordinateBand y B, (q : Real)⁻¹ *
          ∑ r ∈ fourFivePrimeCoordinateBand y B,
            (r : Real)⁻¹ * K p q r := by
  unfold fourFiveActualReciprocalProductThree fourFiveFiniteProductThree
  calc
    (∑ p ∈ Finset.Ioc y B,
        fourFiveAnchoredReciprocalPrimeAtom y p *
          ∑ q ∈ Finset.Ioc y B,
            fourFiveAnchoredReciprocalPrimeAtom y q *
              ∑ r ∈ Finset.Ioc y B,
                fourFiveAnchoredReciprocalPrimeAtom y r * K p q r) =
      ∑ p ∈ Finset.Ioc y B,
        fourFiveAnchoredReciprocalPrimeAtom y p *
          ∑ q ∈ Finset.Ioc y B,
            fourFiveAnchoredReciprocalPrimeAtom y q *
              ∑ r ∈ fourFivePrimeCoordinateBand y B,
                (r : Real)⁻¹ * K p q r := by
      apply Finset.sum_congr rfl
      intro p _hp
      apply congrArg (fun z : Real =>
        fourFiveAnchoredReciprocalPrimeAtom y p * z)
      apply Finset.sum_congr rfl
      intro q _hq
      rw [sum_Ioc_anchoredReciprocal_eq_primeBand]
    _ = ∑ p ∈ Finset.Ioc y B,
        fourFiveAnchoredReciprocalPrimeAtom y p *
          ∑ q ∈ fourFivePrimeCoordinateBand y B, (q : Real)⁻¹ *
            ∑ r ∈ fourFivePrimeCoordinateBand y B,
              (r : Real)⁻¹ * K p q r := by
      apply Finset.sum_congr rfl
      intro p _hp
      rw [sum_Ioc_anchoredReciprocal_eq_primeBand]
    _ = ∑ p ∈ fourFivePrimeCoordinateBand y B, (p : Real)⁻¹ *
        ∑ q ∈ fourFivePrimeCoordinateBand y B, (q : Real)⁻¹ *
          ∑ r ∈ fourFivePrimeCoordinateBand y B,
            (r : Real)⁻¹ * K p q r :=
      sum_Ioc_anchoredReciprocal_eq_primeBand y B _

private theorem sum_fourFivePrimePrefixMovingTerm_one
    (y B : Nat) (t : Real) :
    (∑ q ∈ fourFiveOrderedPrimePrefixSet 1 y B,
        fourFivePrimePrefixMovingTerm q y t) =
      fourFiveActualReciprocalProductOne
        (fourFiveMovingSimplexKernelOne y y
          (fourFiveRealLogCoordinate y t)) y B := by
  rw [fourFiveActualReciprocalProductOne_eq_primeBand]
  unfold fourFiveOrderedPrimePrefixSet
  rw [sum_piFinset_const_succ]
  apply Finset.sum_congr rfl
  intro p hp
  have hpData := mem_fourFivePrimeCoordinateBand.mp hp
  simp [fourFivePrimePrefixMovingTerm, fourFiveMovingSimplexKernelOne,
    fourFiveMovingFaceKernel,
    hpData.1]

private theorem sum_fourFivePrimePrefixMovingTerm_two
    (y B : Nat) (t : Real) :
    (∑ r ∈ fourFiveOrderedPrimePrefixSet 2 y B,
        fourFivePrimePrefixMovingTerm r y t) =
      fourFiveActualReciprocalProductTwo
        (fourFiveMovingSimplexKernelTwo y y
          (fourFiveRealLogCoordinate y t)) y B := by
  rw [fourFiveActualReciprocalProductTwo_eq_primeBand]
  unfold fourFiveOrderedPrimePrefixSet
  rw [sum_piFinset_const_succ]
  apply Finset.sum_congr rfl
  intro p hp
  rw [sum_piFinset_const_succ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hpData := mem_fourFivePrimeCoordinateBand.mp hp
  have hqData := mem_fourFivePrimeCoordinateBand.mp hq
  simp [fourFivePrimePrefixMovingTerm, fourFiveMovingSimplexKernelTwo,
    Fin.sum_univ_two, Fin.prod_univ_two, hpData.1, hqData.1] ;
    split_ifs <;> ring

private theorem sum_fourFivePrimePrefixMovingTerm_three
    (y B : Nat) (t : Real) :
    (∑ s ∈ fourFiveOrderedPrimePrefixSet 3 y B,
        fourFivePrimePrefixMovingTerm s y t) =
      fourFiveActualReciprocalProductThree
        (fourFiveMovingSimplexKernelThree y y
          (fourFiveRealLogCoordinate y t)) y B := by
  rw [fourFiveActualReciprocalProductThree_eq_primeBand]
  unfold fourFiveOrderedPrimePrefixSet
  rw [sum_piFinset_const_succ]
  apply Finset.sum_congr rfl
  intro p hp
  rw [sum_piFinset_const_succ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [sum_piFinset_const_succ]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hcons (r0 : Fin 0 -> Nat) :
      (Fin.cons p (Fin.cons q (Fin.cons r r0)) : Fin 3 -> Nat) =
        fun i => if i = (0 : Fin 3) then p else if i = (1 : Fin 3) then q else r := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hcons]
  have hpData := mem_fourFivePrimeCoordinateBand.mp hp
  have hqData := mem_fourFivePrimeCoordinateBand.mp hq
  have hrData := mem_fourFivePrimeCoordinateBand.mp hr
  simp [fourFivePrimePrefixMovingTerm, fourFiveMovingSimplexKernelThree,
    Fin.sum_univ_three, Fin.prod_univ_three,
    hpData.1, hqData.1, hrData.1] ; split_ifs <;> ring

/-! ## Commuting the finite prefix sum with the outer integral -/

private theorem fourFiveOrderedLastPrimeRealPhysicalLayer_eq_prefixIntegral
    {m y A B : Nat}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveOrderedLastPrimeRealPhysicalLayer m y A B =
      (1 / Real.log (y : Real)) *
        ∫ t in (A : Real)..(B : Real),
          ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
            fourFivePrimePrefixMovingTerm q y t := by
  unfold fourFiveOrderedLastPrimeRealPhysicalLayer
  calc
    (∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
        fourFiveLastPrimeRealPhysicalIntegral q y A B) =
      ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
        (1 / Real.log (y : Real)) *
          ∫ t in (A : Real)..(B : Real),
            fourFivePrimePrefixMovingTerm q y t := by
      apply Finset.sum_congr rfl
      intro q hq
      exact fourFiveLastPrimeRealPhysicalIntegral_eq_prefixMovingTerm
        hy hyA hAB hq
    _ = (1 / Real.log (y : Real)) *
        ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
          ∫ t in (A : Real)..(B : Real),
            fourFivePrimePrefixMovingTerm q y t := by
      rw [Finset.mul_sum]
    _ = (1 / Real.log (y : Real)) *
        ∫ t in (A : Real)..(B : Real),
          ∑ q ∈ fourFiveOrderedPrimePrefixSet m y B,
            fourFivePrimePrefixMovingTerm q y t := by
      rw [intervalIntegral.integral_finset_sum]
      intro q hq
      exact intervalIntegrable_fourFivePrimePrefixMovingTerm
        hy hyA hAB hq

theorem fourFiveOrderedLastPrimeRealPhysicalLayer_zero_eq_physicalActualMoving
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveOrderedLastPrimeRealPhysicalLayer 0 y A B =
      fourFivePhysicalActualMovingLayer 0 y A B := by
  have hyA' : (y : Real) <= (A : Real) := by exact_mod_cast hyA
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hlayer : fourFiveOrderedLastPrimeRealPhysicalLayer 0 y A B =
      ∫ t in (A : Real)..(B : Real), 1 / Real.log t := by
    unfold fourFiveOrderedLastPrimeRealPhysicalLayer
      fourFiveOrderedPrimePrefixSet
      fourFiveLastPrimeRealPhysicalIntegral
      fourFiveLastPrimeRealLower fourFiveLastPrimeRealUpper
      fourFiveRealPrefixProduct
    simp [hyA', hAB']
  rw [hlayer]
  unfold fourFivePhysicalActualMovingLayer
  calc
    (∫ t in (A : Real)..(B : Real), 1 / Real.log t) =
      ∫ t in (A : Real)..(B : Real),
        (1 / Real.log (y : Real)) *
          (fourFiveRealLogCoordinate y t)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htIcc : t ∈ Set.Icc (A : Real) (B : Real) := by
        simpa [Set.uIcc_of_le hAB'] using ht
      have htpos : 0 < t := by
        have hypos : (0 : Real) < (y : Real) := by positivity
        exact hypos.trans_le (hyA'.trans htIcc.1)
      have ht1 : (1 : Real) < t := by
        have hy1 : (1 : Real) < (y : Real) := by
          exact_mod_cast (show 1 < y by omega)
        exact hy1.trans_le (hyA'.trans htIcc.1)
      have hlogy : Real.log (y : Real) ≠ 0 :=
        (Real.log_pos
          (by exact_mod_cast (show 1 < y by omega))).ne'
      have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      unfold fourFiveRealLogCoordinate
      field_simp [hlogy, hlogt]
    _ = (1 / Real.log (y : Real)) *
        ∫ t in (A : Real)..(B : Real),
          (fourFiveRealLogCoordinate y t)⁻¹ := by
      rw [intervalIntegral.integral_const_mul]

theorem fourFiveOrderedLastPrimeRealPhysicalLayer_one_eq_physicalActualMoving
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveOrderedLastPrimeRealPhysicalLayer 1 y A B =
      fourFivePhysicalActualMovingLayer 1 y A B := by
  rw [fourFiveOrderedLastPrimeRealPhysicalLayer_eq_prefixIntegral
    hy hyA hAB]
  unfold fourFivePhysicalActualMovingLayer
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t _ht
  exact sum_fourFivePrimePrefixMovingTerm_one y B t

theorem fourFiveOrderedLastPrimeRealPhysicalLayer_two_eq_physicalActualMoving
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveOrderedLastPrimeRealPhysicalLayer 2 y A B =
      fourFivePhysicalActualMovingLayer 2 y A B := by
  rw [fourFiveOrderedLastPrimeRealPhysicalLayer_eq_prefixIntegral
    hy hyA hAB]
  unfold fourFivePhysicalActualMovingLayer
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t _ht
  exact sum_fourFivePrimePrefixMovingTerm_two y B t

theorem fourFiveOrderedLastPrimeRealPhysicalLayer_three_eq_physicalActualMoving
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveOrderedLastPrimeRealPhysicalLayer 3 y A B =
      fourFivePhysicalActualMovingLayer 3 y A B := by
  rw [fourFiveOrderedLastPrimeRealPhysicalLayer_eq_prefixIntegral
    hy hyA hAB]
  unfold fourFivePhysicalActualMovingLayer
  apply congrArg (fun z : Real => (1 / Real.log (y : Real)) * z)
  apply intervalIntegral.integral_congr
  intro t _ht
  exact sum_fourFivePrimePrefixMovingTerm_three y B t

/-- Exact common-domain identification for every layer in the ordered
four/five mixture. -/
theorem fourFiveOrderedLastPrimeRealPhysicalLayer_eq_physicalActualMovingLayer
    {m y A B : Nat} (hm : m <= 3)
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    fourFiveOrderedLastPrimeRealPhysicalLayer m y A B =
      fourFivePhysicalActualMovingLayer m y A B := by
  interval_cases m
  · exact fourFiveOrderedLastPrimeRealPhysicalLayer_zero_eq_physicalActualMoving
      hy hyA hAB
  · exact fourFiveOrderedLastPrimeRealPhysicalLayer_one_eq_physicalActualMoving
      hy hyA hAB
  · exact fourFiveOrderedLastPrimeRealPhysicalLayer_two_eq_physicalActualMoving
      hy hyA hAB
  · exact fourFiveOrderedLastPrimeRealPhysicalLayer_three_eq_physicalActualMoving
      hy hyA hAB







/-! ## Integrated product replacement and vanishing overrun -/



private theorem intervalIntegrable_fourFivePhysicalActualProductOne
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    IntervalIntegrable
      (fun t => fourFiveActualReciprocalProductOne
        (fourFiveMovingSimplexKernelOne y y
          (fourFiveRealLogCoordinate y t)) y B)
      volume (A : Real) (B : Real) := by
  have hsum : IntervalIntegrable
      (fun t => ∑ q ∈ fourFiveOrderedPrimePrefixSet 1 y B,
        fourFivePrimePrefixMovingTerm q y t)
      volume (A : Real) (B : Real) := by
    apply (IntervalIntegrable.sum (fourFiveOrderedPrimePrefixSet 1 y B)
      (fun q hq => intervalIntegrable_fourFivePrimePrefixMovingTerm
        hy hyA hAB hq)).congr
    intro t _ht
    simp only [Finset.sum_apply]
  apply hsum.congr
  intro t _ht
  exact sum_fourFivePrimePrefixMovingTerm_one y B t

private theorem intervalIntegrable_fourFivePhysicalActualProductTwo
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    IntervalIntegrable
      (fun t => fourFiveActualReciprocalProductTwo
        (fourFiveMovingSimplexKernelTwo y y
          (fourFiveRealLogCoordinate y t)) y B)
      volume (A : Real) (B : Real) := by
  have hsum : IntervalIntegrable
      (fun t => ∑ q ∈ fourFiveOrderedPrimePrefixSet 2 y B,
        fourFivePrimePrefixMovingTerm q y t)
      volume (A : Real) (B : Real) := by
    apply (IntervalIntegrable.sum (fourFiveOrderedPrimePrefixSet 2 y B)
      (fun q hq => intervalIntegrable_fourFivePrimePrefixMovingTerm
        hy hyA hAB hq)).congr
    intro t _ht
    simp only [Finset.sum_apply]
  apply hsum.congr
  intro t _ht
  exact sum_fourFivePrimePrefixMovingTerm_two y B t

private theorem intervalIntegrable_fourFivePhysicalActualProductThree
    {y A B : Nat} (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    IntervalIntegrable
      (fun t => fourFiveActualReciprocalProductThree
        (fourFiveMovingSimplexKernelThree y y
          (fourFiveRealLogCoordinate y t)) y B)
      volume (A : Real) (B : Real) := by
  have hsum : IntervalIntegrable
      (fun t => ∑ q ∈ fourFiveOrderedPrimePrefixSet 3 y B,
        fourFivePrimePrefixMovingTerm q y t)
      volume (A : Real) (B : Real) := by
    apply (IntervalIntegrable.sum (fourFiveOrderedPrimePrefixSet 3 y B)
      (fun q hq => intervalIntegrable_fourFivePrimePrefixMovingTerm
        hy hyA hAB hq)).congr
    intro t _ht
    simp only [Finset.sum_apply]
  apply hsum.congr
  intro t _ht
  exact sum_fourFivePrimePrefixMovingTerm_three y B t

private theorem intervalIntegrable_fourFivePhysicalContinuumProductOne
    {y A B : Nat} (hy : 2 <= y) :
    IntervalIntegrable
      (fun t => fourFiveContinuumLogLogProductOne
        (fourFiveMovingSimplexKernelOne y y
          (fourFiveRealLogCoordinate y t)) y B)
      volume (A : Real) (B : Real) := by
  have hendpoint :=
    intervalIntegrable_fourFiveLebesgueCellEndpointOne
      y B (A : Real) (B : Real)
  apply hendpoint.congr
  intro t _ht
  unfold fourFiveLebesgueCellEndpointOne
  exact (fourFiveContinuumLogLogProductOne_eq_lebesgueCells
    (fourFiveMovingSimplexKernelOne y y
      (fourFiveRealLogCoordinate y t)) hy).symm

private theorem intervalIntegrable_fourFivePhysicalContinuumProductTwo
    {y A B : Nat} (hy : 2 <= y) :
    IntervalIntegrable
      (fun t => fourFiveContinuumLogLogProductTwo
        (fourFiveMovingSimplexKernelTwo y y
          (fourFiveRealLogCoordinate y t)) y B)
      volume (A : Real) (B : Real) := by
  have hendpoint :=
    intervalIntegrable_fourFiveLebesgueCellEndpointTwo
      y B (A : Real) (B : Real)
  apply hendpoint.congr
  intro t _ht
  unfold fourFiveLebesgueCellEndpointTwo
  exact (fourFiveContinuumLogLogProductTwo_eq_lebesgueCells
    (fourFiveMovingSimplexKernelTwo y y
      (fourFiveRealLogCoordinate y t)) hy).symm

private theorem intervalIntegrable_fourFivePhysicalContinuumProductThree
    {y A B : Nat} (hy : 2 <= y) :
    IntervalIntegrable
      (fun t => fourFiveContinuumLogLogProductThree
        (fourFiveMovingSimplexKernelThree y y
          (fourFiveRealLogCoordinate y t)) y B)
      volume (A : Real) (B : Real) := by
  have hendpoint :=
    intervalIntegrable_fourFiveLebesgueCellEndpointThree
      y B (A : Real) (B : Real)
  apply hendpoint.congr
  intro t _ht
  unfold fourFiveLebesgueCellEndpointThree
  exact (fourFiveContinuumLogLogProductThree_eq_lebesgueCells
    (fourFiveMovingSimplexKernelThree y y
      (fourFiveRealLogCoordinate y t)) hy).symm

private theorem abs_scaled_intervalIntegral_sub_le_commonDomain
    {F G : Real -> Real} {a b c C : Real}
    (hab : a <= b) (hc : 0 <= c)
    (hF : IntervalIntegrable F volume a b)
    (hG : IntervalIntegrable G volume a b)
    (hdiff : ∀ t ∈ Set.uIcc a b, |F t - G t| <= C) :
    |c * (∫ t in a..b, F t) - c * (∫ t in a..b, G t)| <=
      c * (b - a) * C := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => F t - G t)
    (fun t ht => by
      simpa only [Real.norm_eq_abs] using
        hdiff t (Set.uIoc_subset_uIcc ht))
  have habs : |∫ t in a..b, F t - G t| <= C * |b - a| := by
    simpa only [Real.norm_eq_abs] using hnorm
  rw [← mul_sub, ← intervalIntegral.integral_sub hF hG,
    abs_mul, abs_of_nonneg hc]
  calc
    c * |∫ t in a..b, F t - G t| <= c * (C * |b - a|) :=
      mul_le_mul_of_nonneg_left habs hc
    _ = c * (b - a) * C := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      ring

theorem fourFivePhysicalProductReplacementError_one_le_outer
    {y A B : Nat}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y) :
    fourFivePhysicalProductReplacementError 1 y A B <=
      (1 / Real.log (y : Real)) * ((B : Real) - (A : Real)) *
        (2 * fourFiveReciprocalBVError y) := by
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hc : 0 <= 1 / Real.log (y : Real) :=
    one_div_nonneg.mpr
      (Real.log_pos
        (by exact_mod_cast (show 1 < y by omega))).le
  unfold fourFivePhysicalProductReplacementError
    fourFivePhysicalActualMovingLayer fourFivePhysicalContinuumCellLayer
  exact abs_scaled_intervalIntegral_sub_le_commonDomain hAB' hc
    (intervalIntegrable_fourFivePhysicalActualProductOne hy hyA hAB)
    (intervalIntegrable_fourFivePhysicalContinuumProductOne hy)
    (fun t _ht => abs_fourFivePhysicalMovingProductOne_sub_cell_le
      hy hcut (hyA.trans hAB))

theorem fourFivePhysicalProductReplacementError_two_le_outer
    {y A B : Nat} {M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M) :
    fourFivePhysicalProductReplacementError 2 y A B <=
      (1 / Real.log (y : Real)) * ((B : Real) - (A : Real)) *
        (4 * fourFiveReciprocalBVError y * M) := by
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hc : 0 <= 1 / Real.log (y : Real) :=
    one_div_nonneg.mpr
      (Real.log_pos
        (by exact_mod_cast (show 1 < y by omega))).le
  unfold fourFivePhysicalProductReplacementError
    fourFivePhysicalActualMovingLayer fourFivePhysicalContinuumCellLayer
  exact abs_scaled_intervalIntegral_sub_le_commonDomain hAB' hc
    (intervalIntegrable_fourFivePhysicalActualProductTwo hy hyA hAB)
    (intervalIntegrable_fourFivePhysicalContinuumProductTwo hy)
    (fun t _ht => abs_fourFivePhysicalMovingProductTwo_sub_cell_le
      hy hcut (hyA.trans hAB) hactualMass hcontinuumMass)

theorem fourFivePhysicalProductReplacementError_three_le_outer
    {y A B : Nat} {M : Real}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M) :
    fourFivePhysicalProductReplacementError 3 y A B <=
      (1 / Real.log (y : Real)) * ((B : Real) - (A : Real)) *
        (6 * fourFiveReciprocalBVError y * M ^ 2) := by
  have hAB' : (A : Real) <= (B : Real) := by exact_mod_cast hAB
  have hc : 0 <= 1 / Real.log (y : Real) :=
    one_div_nonneg.mpr
      (Real.log_pos
        (by exact_mod_cast (show 1 < y by omega))).le
  unfold fourFivePhysicalProductReplacementError
    fourFivePhysicalActualMovingLayer fourFivePhysicalContinuumCellLayer
  exact abs_scaled_intervalIntegral_sub_le_commonDomain hAB' hc
    (intervalIntegrable_fourFivePhysicalActualProductThree hy hyA hAB)
    (intervalIntegrable_fourFivePhysicalContinuumProductThree hy)
    (fun t _ht => abs_fourFivePhysicalMovingProductThree_sub_cell_le
      hy hcut (hyA.trans hAB) hactualMass hcontinuumMass)

theorem fourFivePhysicalProductReplacementError_le_movingFaceBudget
    {m y A B : Nat} {M : Real} (hm : m <= 3)
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M) :
    fourFivePhysicalProductReplacementError m y A B <=
      fourFiveMovingFaceProductError m
        (fourFivePhysicalOuterScaledBVError y A B) M := by
  interval_cases m
  · simp [fourFivePhysicalProductReplacementError_zero,
      fourFiveMovingFaceProductError]
  · have h := fourFivePhysicalProductReplacementError_one_le_outer
      hy hyA hAB hcut
    convert h using 1 ;
      simp [fourFivePhysicalOuterScaledBVError,
        fourFiveMovingFaceProductError] ; ring
  · have h := fourFivePhysicalProductReplacementError_two_le_outer
      hy hyA hAB hcut hactualMass hcontinuumMass
    convert h using 1 ;
      simp [fourFivePhysicalOuterScaledBVError,
        fourFiveMovingFaceProductError] ; ring
  · have h := fourFivePhysicalProductReplacementError_three_le_outer
      hy hyA hAB hcut hactualMass hcontinuumMass
    convert h using 1 ;
      simp [fourFivePhysicalOuterScaledBVError,
        fourFiveMovingFaceProductError] ; ring



/-! ## Fully bounded real-endpoint bridge and factorial assembly -/

private theorem sum_abs_anchoredLogLogCell_eq_lebesgueCell
    {y B : Nat} (hy : 2 <= y) :
    (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) =
      ∑ i ∈ Finset.Ioc y B,
        |fourFiveLogLogLebesgueCellAtom i| := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [fourFiveAnchoredLogLogCellAtom_eq_lebesgueCell hy,
    if_pos (Finset.mem_Ioc.mp hi).1]

private theorem abs_sub_le_three_stage_commonDomain
    (a b c d e : Real) (hbc : b = c) :
    |a - e| <= |a - b| + |c - d| + |d - e| := by
  have hsplit : a - e = (a - b) + (c - d) + (d - e) := by
    rw [← hbc]
    ring
  rw [hsplit]
  calc
    |(a - b) + (c - d) + (d - e)| <=
        |(a - b) + (c - d)| + |d - e| := abs_add_le _ _
    _ <= (|a - b| + |c - d|) + |d - e| :=
      add_le_add_left (abs_add_le _ _) _

private theorem abs_fourFiveRealLastPrimeLayer_sub_fixed_decomposition
    {m y A B : Nat} (hm : m <= 3)
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B) :
    |fourFiveOrderedLastPrimeRealIntegralLayer m y A B -
        fourFiveFixedContinuumLayer m y A B| <=
      fourFivePhysicalProductReplacementError m y A B +
        fourFiveLebesgueCellAggregationError m y A B +
        fourFiveMovingToFixedSimplexError m y A B := by
  have hrealActual :
      fourFiveOrderedLastPrimeRealIntegralLayer m y A B =
        fourFivePhysicalActualMovingLayer m y A B :=
    (fourFiveOrderedLastPrimeRealIntegralLayer_eq_physicalLayer m y A B).trans
      (fourFiveOrderedLastPrimeRealPhysicalLayer_eq_physicalActualMovingLayer
        hm hy hyA hAB)
  have hcell : fourFivePhysicalContinuumCellLayer m y A B =
      fourFivePhysicalLebesgueCellLayer m y A B := by
    interval_cases m
    · exact fourFivePhysicalContinuumCellLayer_zero_eq_lebesgue y A B
    · exact fourFivePhysicalContinuumCellLayer_one_eq_lebesgue hy
    · exact fourFivePhysicalContinuumCellLayer_two_eq_lebesgue hy
    · exact fourFivePhysicalContinuumCellLayer_three_eq_lebesgue hy
  rw [hrealActual]
  simpa only [fourFivePhysicalProductReplacementError,
    fourFiveLebesgueCellAggregationError,
    fourFiveMovingToFixedSimplexError] using
      abs_sub_le_three_stage_commonDomain
        (fourFivePhysicalActualMovingLayer m y A B)
        (fourFivePhysicalContinuumCellLayer m y A B)
        (fourFivePhysicalLebesgueCellLayer m y A B)
        (fourFivePhysicalMovingSimplexLayer m y A B)
        (fourFiveFixedContinuumLayer m y A B) hcell

/-- Every residual between the exact real last-prime integral and the fixed
continuum layer is now either zero or bounded by an explicit displayed
budget. -/
theorem abs_fourFiveRealLastPrimeIntegralLayer_sub_fixed_le_fullyBounded
    {m y A B : Nat} {M : Real} (hm : m <= 3)
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M)
    (hu1 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      2 < fourFiveRealLogCoordinate y t)
    (hu2 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      3 < fourFiveRealLogCoordinate y t)
    (hu3 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      4 < fourFiveRealLogCoordinate y t) :
    |fourFiveOrderedLastPrimeRealIntegralLayer m y A B -
        fourFiveFixedContinuumLayer m y A B| <=
      fourFiveMovingFaceProductError m
          (fourFivePhysicalOuterScaledBVError y A B) M +
        fourFiveLebesgueCellAggregationBudget m y A B M := by
  have hlebesgueMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveLogLogLebesgueCellAtom i|) <= M := by
    rw [← sum_abs_anchoredLogLogCell_eq_lebesgueCell hy]
    exact hcontinuumMass
  have hdecomp := abs_fourFiveRealLastPrimeLayer_sub_fixed_decomposition
    (m := m) (y := y) (A := A) (B := B) hm hy hyA hAB
  have hproduct := fourFivePhysicalProductReplacementError_le_movingFaceBudget
    (m := m) (y := y) (A := A) (B := B) (M := M)
    hm hy hyA hAB hcut hactualMass hcontinuumMass
  have haggregation := fourFiveLebesgueCellAggregationError_le_budget
    (m := m) (y := y) (A := A) (B := B) (M := M)
    hm hy hyA hAB hlebesgueMass
  have hmove : fourFiveMovingToFixedSimplexError m y A B = 0 := by
    interval_cases m
    · exact fourFiveMovingToFixedSimplexError_zero y A B
    · exact fourFiveMovingToFixedSimplexError_one_eq_zero hu1
    · exact fourFiveMovingToFixedSimplexError_two_eq_zero hu2
    · exact fourFiveMovingToFixedSimplexError_three_eq_zero hu3
  calc
    |fourFiveOrderedLastPrimeRealIntegralLayer m y A B -
        fourFiveFixedContinuumLayer m y A B| <=
      fourFivePhysicalProductReplacementError m y A B +
        fourFiveLebesgueCellAggregationError m y A B +
        fourFiveMovingToFixedSimplexError m y A B := hdecomp
    _ <= fourFiveMovingFaceProductError m
          (fourFivePhysicalOuterScaledBVError y A B) M +
        fourFiveLebesgueCellAggregationBudget m y A B M + 0 :=
      add_le_add (add_le_add hproduct haggregation) (le_of_eq hmove)
    _ = fourFiveMovingFaceProductError m
          (fourFivePhysicalOuterScaledBVError y A B) M +
        fourFiveLebesgueCellAggregationBudget m y A B M := by ring



private theorem abs_fourFiveOrderedPrimeLayerMass_sub_fixed_le_realEndpoint
    {m y A B : Nat} {C X0 M : Real} (hm : m <= 3)
    (hC : 0 < C) (hX0 : 3 <= X0) (hyX0 : X0 <= (y : Real))
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M)
    (hu1 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      2 < fourFiveRealLogCoordinate y t)
    (hu2 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      3 < fourFiveRealLogCoordinate y t)
    (hu3 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      4 < fourFiveRealLogCoordinate y t)
    (hPNT : ∀ a b : Real, X0 <= a -> a <= b ->
      abs (((Nat.primeCounting ⌊b⌋₊ : Real) -
          (Nat.primeCounting ⌊a⌋₊ : Real)) -
          (∫ v in a..b, 1 / Real.log v)) <=
        3 * C * b / Real.log a ^ 5) :
    |(fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) -
        fourFiveFixedContinuumLayer m y A B| <=
      fourFiveOrderedLastPrimeRealEndpointErrorLayer C m y A B +
        fourFiveMovingFaceProductError m
          (fourFivePhysicalOuterScaledBVError y A B) M +
        fourFiveLebesgueCellAggregationBudget m y A B M := by
  have hend := abs_fourFiveOrderedPrimeLayerMass_sub_realLastPrimeIntegral_le
    (m := m) (y := y) (A := A) (B := B) (C := C) (X0 := X0)
    hC hX0 hyX0 hPNT
  have hbridge :=
    abs_fourFiveRealLastPrimeIntegralLayer_sub_fixed_le_fullyBounded
      (m := m) (y := y) (A := A) (B := B) (M := M)
      hm hy hyA hAB hcut hactualMass hcontinuumMass hu1 hu2 hu3
  calc
    |(fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) -
        fourFiveFixedContinuumLayer m y A B| <=
      |(fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) -
        fourFiveOrderedLastPrimeRealIntegralLayer m y A B| +
      |fourFiveOrderedLastPrimeRealIntegralLayer m y A B -
        fourFiveFixedContinuumLayer m y A B| := by
      rw [show
        (fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) -
            fourFiveFixedContinuumLayer m y A B =
          ((fourFiveOrderedPrimeLayerMass (m + 1) y A B : Real) -
            fourFiveOrderedLastPrimeRealIntegralLayer m y A B) +
          (fourFiveOrderedLastPrimeRealIntegralLayer m y A B -
            fourFiveFixedContinuumLayer m y A B) by ring]
      exact abs_add_le _ _
    _ <= fourFiveOrderedLastPrimeRealEndpointErrorLayer C m y A B +
        (fourFiveMovingFaceProductError m
          (fourFivePhysicalOuterScaledBVError y A B) M +
          fourFiveLebesgueCellAggregationBudget m y A B M) :=
      add_le_add hend hbridge
    _ = fourFiveOrderedLastPrimeRealEndpointErrorLayer C m y A B +
        fourFiveMovingFaceProductError m
          (fourFivePhysicalOuterScaledBVError y A B) M +
        fourFiveLebesgueCellAggregationBudget m y A B M := by ring

/-- Final ordered-mixture estimate assembled directly from the exact
real-endpoint PNT branch.  Every continuum residual is explicit, bounded,
or proved zero. -/
theorem fourFiveOrderedPrimeMixtureEstimate_realEndpoint_fullyBounded
    {y A B : Nat} {C X0 M : Real}
    (hC : 0 < C) (hX0 : 3 <= X0) (hyX0 : X0 <= (y : Real))
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M)
    (hu1 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      2 < fourFiveRealLogCoordinate y t)
    (hu2 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      3 < fourFiveRealLogCoordinate y t)
    (hu3 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      4 < fourFiveRealLogCoordinate y t)
    (hPNT : ∀ a b : Real, X0 <= a -> a <= b ->
      abs (((Nat.primeCounting ⌊b⌋₊ : Real) -
          (Nat.primeCounting ⌊a⌋₊ : Real)) -
          (∫ v in a..b, 1 / Real.log v)) <=
        3 * C * b / Real.log a ^ 5) :
    FourFiveOrderedPrimeMixtureEstimate y A B
      (fourFiveContinuumOrderedMixtureMain y A B)
      (fourFiveRealEndpointFullyBoundedAssemblyError C y A B M) := by
  have h0 := abs_fourFiveOrderedPrimeLayerMass_sub_fixed_le_realEndpoint
    (m := 0) (y := y) (A := A) (B := B) (C := C) (X0 := X0) (M := M)
    (by norm_num) hC hX0 hyX0 hy hyA hAB hcut
      hactualMass hcontinuumMass hu1 hu2 hu3 hPNT
  have h1 := abs_fourFiveOrderedPrimeLayerMass_sub_fixed_le_realEndpoint
    (m := 1) (y := y) (A := A) (B := B) (C := C) (X0 := X0) (M := M)
    (by norm_num) hC hX0 hyX0 hy hyA hAB hcut
      hactualMass hcontinuumMass hu1 hu2 hu3 hPNT
  have h2 := abs_fourFiveOrderedPrimeLayerMass_sub_fixed_le_realEndpoint
    (m := 2) (y := y) (A := A) (B := B) (C := C) (X0 := X0) (M := M)
    (by norm_num) hC hX0 hyX0 hy hyA hAB hcut
      hactualMass hcontinuumMass hu1 hu2 hu3 hPNT
  have h3 := abs_fourFiveOrderedPrimeLayerMass_sub_fixed_le_realEndpoint
    (m := 3) (y := y) (A := A) (B := B) (C := C) (X0 := X0) (M := M)
    (by norm_num) hC hX0 hyX0 hy hyA hAB hcut
      hactualMass hcontinuumMass hu1 hu2 hu3 hPNT
  unfold fourFiveContinuumOrderedMixtureMain
    fourFiveRealEndpointFullyBoundedAssemblyError
  exact fourFiveOrderedPrimeMixtureEstimate_of_layerBounds
    (y := y) (A := A) (B := B)
    (by simpa [fourFiveFixedContinuumLayer,
      fourFiveMovingFaceProductError,
      fourFiveLebesgueCellAggregationBudget] using h0)
    (by simpa [fourFiveFixedContinuumLayer] using h1)
    (by simpa [fourFiveFixedContinuumLayer] using h2)
    (by simpa [fourFiveFixedContinuumLayer] using h3)

/-- Paper-facing one-integral form of the fully bounded real-endpoint
assembly.  The padded four/five range both supplies the three strict
moving-simplex face inequalities and identifies the factorial layerwise main
with the integral of `fourFiveContinuumMixtureKernel`. -/
theorem
    fourFiveOrderedPrimeMixtureEstimate_realEndpoint_fullyBounded_mixtureIntegral
    {y A B : Nat} {C X0 M : Real}
    (hC : 0 < C) (hX0 : 3 <= X0) (hyX0 : X0 <= (y : Real))
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hactualMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredReciprocalPrimeAtom y i|) <= M)
    (hcontinuumMass :
      (∑ i ∈ Finset.Ioc y B,
        |fourFiveAnchoredLogLogCellAtom y i|) <= M)
    (hrange : ∀ t ∈ Set.Icc (A : Real) (B : Real),
      fourFiveRealLogCoordinate y t ∈
        Set.Icc ((41 : Real) / 10) ((47 : Real) / 10))
    (hPNT : ∀ a b : Real, X0 <= a -> a <= b ->
      abs (((Nat.primeCounting ⌊b⌋₊ : Real) -
          (Nat.primeCounting ⌊a⌋₊ : Real)) -
          (∫ v in a..b, 1 / Real.log v)) <=
        3 * C * b / Real.log a ^ 5) :
    FourFiveOrderedPrimeMixtureEstimate y A B
      (fourFiveContinuumMixtureIntegralMain y A B)
      (fourFiveRealEndpointFullyBoundedAssemblyError C y A B M) := by
  have hAB' : (A : Real) <= (B : Real) := by
    exact_mod_cast hAB
  have hu3 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      4 < fourFiveRealLogCoordinate y t := by
    intro t ht
    have htIcc : t ∈ Set.Icc (A : Real) (B : Real) := by
      simpa [Set.uIcc_of_le hAB'] using ht
    linarith [(hrange t htIcc).1]
  have hu2 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      3 < fourFiveRealLogCoordinate y t := by
    intro t ht
    linarith [hu3 t ht]
  have hu1 : ∀ t ∈ Set.uIcc (A : Real) (B : Real),
      2 < fourFiveRealLogCoordinate y t := by
    intro t ht
    linarith [hu3 t ht]
  have hordered :=
    fourFiveOrderedPrimeMixtureEstimate_realEndpoint_fullyBounded
      (y := y) (A := A) (B := B) (C := C) (X0 := X0) (M := M)
      hC hX0 hyX0 hy hyA hAB hcut hactualMass hcontinuumMass
      hu1 hu2 hu3 hPNT
  have hrange' :
      ∀ t ∈ Set.Icc (A : Real) (B : Real),
        Real.log t / Real.log (y : Real) ∈
          Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
    simpa only [fourFiveRealLogCoordinate] using hrange
  have hmain :=
    fourFiveContinuumOrderedMixtureMain_eq_mixtureIntegralMain_of_paperRange
      (y := y) (A := A) (B := B) hy hyA hAB hrange'
  rw [hmain] at hordered
  exact hordered

end Erdos390.WholePaper.BankPaperRealization

end

/- Source module: Erdos390.WholePaper.BankPaperFourFiveSignedCoreErrorAdapter -/
section


/-!
# Error adapter from the four/five assembly to a signed smooth core

The four/five continuum calculation ends with a completely explicit error
ledger.  This file performs the remaining algebra needed by the signed
exceptional-core argument:

* compress the four factorially weighted assembly errors to one
  `Z / log(y)^3` bound;
* add the repeated-prime transfer and convert `log(y)` to the paper scale
  `L`;
* freeze the continuum mixture kernel at one reference logarithmic
  coordinate;
* expose the exact balanced normalization for the paper multiplicity
  `K0 + 1`;
* combine three independently estimated physical intervals without losing
  the signed periodic main term.

The module deliberately does not identify a literal smooth-core fibre with
the three rough intervals.  That finite reindexing is an independent input
to the final connector.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PrimeBandQuadrature
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Compression of the explicit four-layer error ledger -/





theorem fourFiveEndpointFactorialMassPolynomial_nonneg
    {M : Real} (hM : 0 <= M) :
    0 <= fourFiveEndpointFactorialMassPolynomial M := by
  unfold fourFiveEndpointFactorialMassPolynomial
  positivity

theorem fourFiveTransferFactorialMassPolynomial_nonneg
    {M : Real} (hM : 0 <= M) :
    0 <= fourFiveTransferFactorialMassPolynomial M := by
  unfold fourFiveTransferFactorialMassPolynomial
  positivity



theorem fourFiveSignedCoreAssemblyLogCubeConstant_nonneg
    {C M : Real} (hC : 0 <= C) (hM : 0 <= M) :
    0 <= fourFiveSignedCoreAssemblyLogCubeConstant C M := by
  unfold fourFiveSignedCoreAssemblyLogCubeConstant
  have hU : 0 <= fullReciprocalSumUniformConstant :=
    fullReciprocalSumUniformConstant_pos.le
  have hendpoint :=
    fourFiveEndpointFactorialMassPolynomial_nonneg hM
  have htransfer :=
    fourFiveTransferFactorialMassPolynomial_nonneg hM
  positivity



/-- Add the exact ordered-to-rough transfer and convert `log(y)` to `L`.

This theorem consumes the ordered-mixture estimate produced by the fully
bounded FourFive assembly.  It is therefore a clean rate boundary for each
physical interval used by the signed-core reindexing. -/
theorem abs_fourFiveRoughInterval_card_sub_mixtureIntegral_le_paperRate
    {C M Z Lpaper : Real} {y A B : Nat}
    (hC : 0 <= C) (hM : 0 <= M)
    (hy : 2 <= y) (hA : 1 <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (hOmega : B < (y + 1) ^ 5) (hyB : y <= B)
    (hlogOne : 1 <= Real.log (y : Real))
    (hlogLeY : Real.log (y : Real) <= (y : Real))
    (hlogCubeLeY : Real.log (y : Real) ^ 3 <= (y : Real))
    (hZ : (B : Real) <= Z) (hZ0 : 0 <= Z)
    (hL : 0 < Lpaper)
    (hlogLower : (1 / 5 : Real) * Lpaper <= Real.log (y : Real))
    (hprimeMass : fourFivePrimeCoordinateReciprocalMass y B <= M)
    (hordered : FourFiveOrderedPrimeMixtureEstimate y A B
      (fourFiveContinuumMixtureIntegralMain y A B)
      (fourFiveRealEndpointFullyBoundedAssemblyError C y A B M)) :
    abs (((fourFiveRoughInterval y A B).card : Real) -
        fourFiveContinuumMixtureIntegralMain y A B) <=
      (125 *
        (1 + fourFiveSignedCoreAssemblyLogCubeConstant C M)) *
          (Z / Lpaper ^ 3) := by
  have hlogPos : 0 < Real.log (y : Real) := by linarith
  have hassembly :=
    fourFiveRealEndpointFullyBoundedAssemblyError_le_logCube
      hC hM hy hAB hcut hlogOne hlogLeY hZ hZ0 hprimeMass
  have hrough :=
    abs_fourFiveRoughInterval_card_sub_mainTerm_le_div_add_error
      hA hOmega (by omega : 0 < y) hyB hordered
  have hrepeated :
      (B : Real) / (y : Real) <=
        Z / Real.log (y : Real) ^ 3 := by
    apply (div_le_div_iff₀
      (by positivity : (0 : Real) < (y : Real))
      (pow_pos hlogPos 3)).2
    calc
      (B : Real) * Real.log (y : Real) ^ 3 <=
          Z * Real.log (y : Real) ^ 3 :=
        mul_le_mul_of_nonneg_right hZ (pow_nonneg hlogPos.le 3)
      _ <= Z * (y : Real) :=
        mul_le_mul_of_nonneg_left hlogCubeLeY hZ0
  have hlogRate :
      Z / Real.log (y : Real) ^ 3 <= 125 * (Z / Lpaper ^ 3) := by
    have hfive :
        Lpaper <= 5 * Real.log (y : Real) := by
      nlinarith [hlogLower]
    have hpow :
        Lpaper ^ 3 <=
          (5 * Real.log (y : Real)) ^ 3 :=
      pow_le_pow_left₀ hL.le hfive 3
    rw [show 125 * (Z / Lpaper ^ 3) =
      (125 * Z) / Lpaper ^ 3 by ring]
    apply (div_le_div_iff₀
      (pow_pos hlogPos 3) (pow_pos hL 3)).2
    calc
      Z * Lpaper ^ 3 <=
          Z * (5 * Real.log (y : Real)) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hZ0
      _ = 125 * Z * Real.log (y : Real) ^ 3 := by ring
      _ = (125 * Z) * Real.log (y : Real) ^ 3 := by ring
  have hconstant0 :
      0 <= fourFiveSignedCoreAssemblyLogCubeConstant C M :=
    fourFiveSignedCoreAssemblyLogCubeConstant_nonneg hC hM
  calc
    abs (((fourFiveRoughInterval y A B).card : Real) -
        fourFiveContinuumMixtureIntegralMain y A B) <=
      (B : Real) / (y : Real) +
        fourFiveRealEndpointFullyBoundedAssemblyError C y A B M := hrough
    _ <= Z / Real.log (y : Real) ^ 3 +
        fourFiveSignedCoreAssemblyLogCubeConstant C M *
          (Z / Real.log (y : Real) ^ 3) :=
      add_le_add hrepeated hassembly
    _ =
        (1 + fourFiveSignedCoreAssemblyLogCubeConstant C M) *
          (Z / Real.log (y : Real) ^ 3) := by ring
    _ <=
        (1 + fourFiveSignedCoreAssemblyLogCubeConstant C M) *
          (125 * (Z / Lpaper ^ 3)) :=
      mul_le_mul_of_nonneg_left hlogRate (by linarith [hconstant0])
    _ =
        (125 *
          (1 + fourFiveSignedCoreAssemblyLogCubeConstant C M)) *
            (Z / Lpaper ^ 3) := by ring

/-! ## Freezing the common continuum kernel -/







/-! ### Quotient endpoints and ideal physical lengths -/

/-- The integer length of a divided half-open interval differs from its
ideal real divided length by at most one. -/
theorem abs_natQuotientIntervalLength_sub_realLength_le_one
    {lo hi b : Nat} (hb : 0 < b) (hlohi : lo <= hi) :
    |((((hi / b - lo / b : Nat) : Real)) -
        (((hi - lo : Nat) : Real) / (b : Real)))| <= 1 := by
  exact
    (quotientIocLength_sub_realLengthDiv_abs_lt_one
      (D := b) (lo := lo) (hi := hi) hb hlohi).le



/-! ## Exact `K0+1` balance and signed three-interval algebra -/





/-- Paper-scale corollary of the preceding algebra.

The two short intervals may be estimated at `Z/L^3+1`, whereas the broad
interval is only needed at `Z/L^2+1`: its coefficient `beta/L` supplies the
missing logarithm. -/
theorem abs_balanced_three_interval_sub_periodic_frozen_le_paperRate
    {W K0 n b : Nat} {c beta kernelValue : Real}
    {Nplus Nhigh Nbroad Cplus Chigh Cbroad Z : Real}
    (hc : 0 < c) (hn : 2 <= n)
    (hLone : 1 <= L n) (hZ : 0 <= Z)
    (hplus :
      |Nplus -
        (kernelValue / Real.log (yNat n : Real)) *
          ((upperTailLength c n : Real) / (b : Real))| <=
        Cplus * (Z / L n ^ 3 + 1))
    (hhigh :
      |Nhigh -
        (kernelValue / Real.log (yNat n : Real)) *
          ((((K0 + 1) * upperTailLength c n : Nat) : Real) /
            (b : Real))| <=
        Chigh * (Z / L n ^ 3 + 1))
    (hbroad :
      |Nbroad -
        (kernelValue / Real.log (yNat n : Real)) *
          ((((n - (K0 + 1) * upperTailLength c n : Nat) : Real)) /
            (b : Real))| <=
        Cbroad * (Z / L n ^ 2 + 1))
    (_hCplus : 0 <= Cplus) (hChigh : 0 <= Chigh)
    (hCbroad : 0 <= Cbroad) :
    |Nplus -
        (if Nat.Coprime b (roughHeadModulus W) then (1 : Real) else 0) *
          (roughHeadBalancedAlpha W n (upperTailLength c n) (K0 + 1)
              beta (L n) * Nhigh +
            (beta / L n) * Nbroad) -
        ((kernelValue / Real.log (yNat n : Real)) *
          ((upperTailLength c n : Real) / (b : Real)) *
            roughHeadPeriodicCoreCoefficient W b)| <=
      (Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        |beta| * Cbroad) *
          (Z / L n ^ 3 + 1) := by
  have hscale : 0 < secondOrderScale n := secondOrderScale_pos hn
  have htailPos : 0 < upperTailLength c n := by
    unfold upperTailLength
    exact Nat.ceil_pos.mpr (mul_pos hc hscale)
  have hKh : 0 < (K0 + 1) * upperTailLength c n :=
    Nat.mul_pos (by omega) htailPos
  have hbase :=
    abs_balanced_three_interval_sub_periodic_frozen_le
      (W := W) (K0 := K0) (n := n)
      (h := upperTailLength c n) (b := b)
      (beta := beta) (ell := L n)
      (logY := Real.log (yNat n : Real))
      (kernelValue := kernelValue)
      (Nplus := Nplus) (Nhigh := Nhigh) (Nbroad := Nbroad)
      (Eplus := Cplus * (Z / L n ^ 3 + 1))
      (Ehigh := Chigh * (Z / L n ^ 3 + 1))
      (Ebroad := Cbroad * (Z / L n ^ 2 + 1))
      hKh hplus hhigh hbroad
  have halpha :
      |roughHeadBalancedAlpha W n (upperTailLength c n) (K0 + 1)
          beta (L n)| <=
        roughBalancedAlphaConstant W K0 c beta := by
    simpa only [roughBalancedAlphaConstant] using
      roughHeadBalancedAlpha_succ_abs_le W K0 hc hn
  have hL : 0 < L n := L_pos (by omega)
  have hshort0 : 0 <= Z / L n ^ 3 + 1 := by positivity
  have hbroadScale :
      (1 / L n) * (Z / L n ^ 2 + 1) <=
        Z / L n ^ 3 + 1 := by
    have hinv : 1 / L n <= 1 := (div_le_one hL).2 hLone
    calc
      (1 / L n) * (Z / L n ^ 2 + 1) =
          Z / L n ^ 3 + 1 / L n := by ring
      _ <= Z / L n ^ 3 + 1 := add_le_add_right hinv _
  calc
    _ <=
      Cplus * (Z / L n ^ 3 + 1) +
        |roughHeadBalancedAlpha W n (upperTailLength c n) (K0 + 1)
          beta (L n)| *
          (Chigh * (Z / L n ^ 3 + 1)) +
        |beta / L n| *
          (Cbroad * (Z / L n ^ 2 + 1)) := hbase
    _ <=
      Cplus * (Z / L n ^ 3 + 1) +
        roughBalancedAlphaConstant W K0 c beta *
          (Chigh * (Z / L n ^ 3 + 1)) +
        |beta| * Cbroad * (Z / L n ^ 3 + 1) := by
      have hhighTerm :
          |roughHeadBalancedAlpha W n (upperTailLength c n) (K0 + 1)
              beta (L n)| *
              (Chigh * (Z / L n ^ 3 + 1)) <=
            roughBalancedAlphaConstant W K0 c beta *
              (Chigh * (Z / L n ^ 3 + 1)) :=
        mul_le_mul_of_nonneg_right halpha
          (mul_nonneg hChigh hshort0)
      have hbroadTerm :
          |beta / L n| * (Cbroad * (Z / L n ^ 2 + 1)) <=
            |beta| * Cbroad * (Z / L n ^ 3 + 1) := by
        calc
          |beta / L n| * (Cbroad * (Z / L n ^ 2 + 1)) <=
              (|beta| / L n) *
                (Cbroad * (Z / L n ^ 2 + 1)) := by
            rw [abs_div, abs_of_pos hL]
          _ =
              (|beta| * Cbroad) *
                ((1 / L n) * (Z / L n ^ 2 + 1)) := by ring
          _ <= (|beta| * Cbroad) * (Z / L n ^ 3 + 1) :=
            mul_le_mul_of_nonneg_left hbroadScale
              (mul_nonneg (abs_nonneg beta) hCbroad)
      exact add_le_add (add_le_add le_rfl hhighTerm) hbroadTerm
    _ =
      (Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        |beta| * Cbroad) *
          (Z / L n ^ 3 + 1) := by ring

/-! ## Positive cutoff-band algebra -/



end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalClippedIntervalGeometry -/
section


/-!
# Endpoint geometry for the three clipped signed exceptional intervals

This file isolates the elementary endpoint work needed before applying the
four/five rough-interval estimate to the three physical intervals in the
signed exceptional core.

There are two separate layers.

* A common endpoint certificate controls the literal real exceptional floor,
  the fifth-power rough chamber, and the padded logarithmic coordinate range.
* For a fixed positive smooth core, each clipped physical interval is either
  empty or satisfies exactly the endpoint hypotheses consumed by the
  four/five counting and kernel-freezing adapters.

The common certificate is proved eventually from
`0 <= deltaStar < 1/18`.  In particular, the proof retains both rounding
operations: the exceptional lower endpoint is a natural floor, while the
smooth-core prefix is bounded by twice the natural ceiling
`tangentPaperExceptionalCutoff`.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale
open Erdos390.Full.PaperScaleMarkedCell

noncomputable section

namespace BankPaperRealization

/-! ## Named endpoints and the exact adapter geometry -/





theorem roughCanonicalExceptionalClippedRoughInterval_eq_endpoints
    (n b lo hi : Nat) (deltaStar : Real) :
    roughCanonicalExceptionalClippedRoughInterval
        n deltaStar b lo hi =
      fourFiveRoughInterval (yNat n)
        (roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b lo)
        (roughCanonicalExceptionalPhysicalUpperEndpoint b hi) := by
  rfl





/-- The geometry structure exposes the hypotheses used verbatim by
`abs_fourFiveRoughInterval_card_sub_mixtureIntegral_le_paperRate`.
The last inequality supplies its natural choice of scale `Z`. -/
theorem
    RoughCanonicalExceptionalPhysicalIntervalGeometry.counting_inputs
    {n b A B : Nat} {deltaStar : Real}
    (h :
      RoughCanonicalExceptionalPhysicalIntervalGeometry
        n deltaStar b A B) :
    1 <= A ∧ A <= B ∧ B < (yNat n + 1) ^ 5 ∧
      yNat n <= B ∧
      (∀ t ∈ Set.Icc (A : Real) (B : Real),
        Real.log t / Real.log (yNat n : Real) ∈
          Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) ∧
      (B : Real) <= (3 * n / b + 1 : Nat) := by
  refine ⟨h.lower_pos, h.lower_le_upper, h.omega_chamber,
    h.rough_cutoff_le_lower.trans h.lower_le_upper,
    h.padded_log_range, ?_⟩
  exact_mod_cast h.upper_le_paperScale

/-! ## Empty-interval handling -/

theorem fourFiveRoughInterval_eq_empty_of_upper_le_lower
    {y A B : Nat} (hBA : B <= A) :
    fourFiveRoughInterval y A B = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have hrData := mem_fourFiveRoughInterval.mp hr
  omega

theorem roughCanonicalExceptionalClippedRoughInterval_eq_empty
    {n b lo hi : Nat} {deltaStar : Real}
    (hBA :
      roughCanonicalExceptionalPhysicalUpperEndpoint b hi <=
        roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b lo) :
    roughCanonicalExceptionalClippedRoughInterval
        n deltaStar b lo hi = ∅ := by
  rw [roughCanonicalExceptionalClippedRoughInterval_eq_endpoints]
  exact fourFiveRoughInterval_eq_empty_of_upper_le_lower hBA



/-! ## A common certificate gives every nonempty clipped interval -/

theorem roughCanonicalExceptionalClippedInterval_geometry
    {n b lo hi : Nat} {deltaStar : Real}
    (hcommon :
      RoughCanonicalExceptionalCommonEndpointGeometry n deltaStar)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hAB :
      roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b lo <=
        roughCanonicalExceptionalPhysicalUpperEndpoint b hi)
    (hhi : hi <= 3 * n) :
    RoughCanonicalExceptionalPhysicalIntervalGeometry
      n deltaStar b
      (roughCanonicalExceptionalPhysicalLowerEndpoint
        n deltaStar b lo)
      (roughCanonicalExceptionalPhysicalUpperEndpoint b hi) := by
  let A :=
    roughCanonicalExceptionalPhysicalLowerEndpoint
      n deltaStar b lo
  let B := roughCanonicalExceptionalPhysicalUpperEndpoint b hi
  have hbData := Finset.mem_Icc.mp hb
  have hcutA :
      roughCanonicalRealExceptionalRoughCutoff n deltaStar <= A := by
    exact le_max_right _ _
  have hBHi : B <= hi := by
    dsimp only [B, roughCanonicalExceptionalPhysicalUpperEndpoint]
    exact Nat.div_le_self _ _
  have hBThree : B <= 3 * n := hBHi.trans hhi
  have hBScale : B <= 3 * n / b + 1 := by
    have hdiv : B <= 3 * n / b := by
      dsimp only [B, roughCanonicalExceptionalPhysicalUpperEndpoint]
      exact Nat.div_le_div_right hhi
    omega
  refine
    { core_pos := hbData.1
      core_le_cutoff := hbData.2
      lower_pos := hcommon.exceptional_floor_pos.trans hcutA
      lower_le_upper := by simpa only [A, B] using hAB
      upper_le_paperScale := by simpa only [B] using hBScale
      rough_cutoff_le_lower :=
        hcommon.rough_cutoff_le_exceptional_floor.trans hcutA
      omega_chamber := hBThree.trans_lt hcommon.omega_cap
      padded_log_range := ?_ }
  intro t ht
  apply hcommon.padded_log_range t
  constructor
  · have hcutAR :
        (roughCanonicalRealExceptionalRoughCutoff
          n deltaStar : Real) <= (A : Real) := by
      exact_mod_cast hcutA
    exact hcutAR.trans ht.1
  · have hBThreeR : (B : Real) <= ((3 * n : Nat) : Real) := by
      exact_mod_cast hBThree
    exact ht.2.trans hBThreeR

/-- Every clipped interval is either in the exact four/five geometry or is
literally empty. -/
theorem roughCanonicalExceptionalClippedInterval_geometry_or_empty
    {n b lo hi : Nat} {deltaStar : Real}
    (hcommon :
      RoughCanonicalExceptionalCommonEndpointGeometry n deltaStar)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hhi : hi <= 3 * n) :
    RoughCanonicalExceptionalPhysicalIntervalGeometry
        n deltaStar b
        (roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b lo)
        (roughCanonicalExceptionalPhysicalUpperEndpoint b hi) ∨
      roughCanonicalExceptionalClippedRoughInterval
          n deltaStar b lo hi = ∅ := by
  by_cases hAB :
      roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b lo <=
        roughCanonicalExceptionalPhysicalUpperEndpoint b hi
  · exact Or.inl
      (roughCanonicalExceptionalClippedInterval_geometry
        hcommon hb hAB hhi)
  · exact Or.inr
      (roughCanonicalExceptionalClippedRoughInterval_eq_empty
        (by omega))

/-- Simultaneous endpoint alternative for the upper, high, and broad
physical pieces at the actual positive depth `K0+1`. -/
theorem roughCanonicalExceptional_threePhysicalIntervals_geometry_or_empty
    {n K0 b : Nat} {c deltaStar : Real}
    (hcommon :
      RoughCanonicalExceptionalCommonEndpointGeometry n deltaStar)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (htail : upperTailLength c n <= n) :
    (RoughCanonicalExceptionalPhysicalIntervalGeometry
        n deltaStar b
        (roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b (2 * n))
        (roughCanonicalExceptionalPhysicalUpperEndpoint
          b (2 * n + upperTailLength c n)) ∨
      roughCanonicalExceptionalUpperPhysicalRoughInterval
          n (upperTailLength c n) deltaStar b = ∅) ∧
    (RoughCanonicalExceptionalPhysicalIntervalGeometry
        n deltaStar b
        (roughCanonicalExceptionalPhysicalLowerEndpoint n deltaStar b
          (2 * n - (K0 + 1) * upperTailLength c n))
        (roughCanonicalExceptionalPhysicalUpperEndpoint b (2 * n)) ∨
      roughCanonicalExceptionalHighPhysicalRoughInterval
          n (upperTailLength c n) (K0 + 1) deltaStar b = ∅) ∧
    (RoughCanonicalExceptionalPhysicalIntervalGeometry
        n deltaStar b
        (roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b n)
        (roughCanonicalExceptionalPhysicalUpperEndpoint b
          (2 * n - (K0 + 1) * upperTailLength c n)) ∨
      roughCanonicalExceptionalBroadPhysicalRoughInterval
          n (upperTailLength c n) (K0 + 1) deltaStar b = ∅) := by
  have hupper :
      2 * n + upperTailLength c n <= 3 * n := by omega
  have hhigh : 2 * n <= 3 * n := by omega
  have hbroad :
      2 * n - (K0 + 1) * upperTailLength c n <= 3 * n := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa only [
      roughCanonicalExceptionalUpperPhysicalRoughInterval] using
      (roughCanonicalExceptionalClippedInterval_geometry_or_empty
        (n := n) (b := b) (lo := 2 * n)
        (hi := 2 * n + upperTailLength c n)
        (deltaStar := deltaStar) hcommon hb hupper)
  · simpa only [
      roughCanonicalExceptionalHighPhysicalRoughInterval] using
      (roughCanonicalExceptionalClippedInterval_geometry_or_empty
        (n := n) (b := b)
        (lo := 2 * n - (K0 + 1) * upperTailLength c n)
        (hi := 2 * n) (deltaStar := deltaStar)
        hcommon hb hhigh)
  · simpa only [
      roughCanonicalExceptionalBroadPhysicalRoughInterval] using
      (roughCanonicalExceptionalClippedInterval_geometry_or_empty
        (n := n) (b := b) (lo := n)
        (hi := 2 * n - (K0 + 1) * upperTailLength c n)
        (deltaStar := deltaStar) hcommon hb hbroad)

/-! ## The literal exceptional floor dominates `n^(1-deltaStar)` -/

theorem rpow_one_sub_le_roughCanonicalRealExceptionalRoughCutoff
    {n : Nat} {deltaStar : Real}
    (hn : 1 <= n) (_hdelta : 0 <= deltaStar)
    (hdeltaOne : deltaStar <= 1) :
    (n : Real) ^ (1 - deltaStar) <=
      (roughCanonicalRealExceptionalRoughCutoff
        n deltaStar : Real) := by
  have hnReal : (0 : Real) < (n : Real) := by positivity
  have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hn
  have hpowerOne :
      (1 : Real) <= (n : Real) ^ (1 - deltaStar) :=
    Real.one_le_rpow hnOne (sub_nonneg.mpr hdeltaOne)
  have hquotient :
      2 * (n : Real) / (n : Real) ^ deltaStar =
        2 * (n : Real) ^ (1 - deltaStar) := by
    rw [Real.rpow_sub hnReal, Real.rpow_one]
    ring
  have hfloor :=
    Nat.lt_floor_add_one
      (2 * (n : Real) / (n : Real) ^ deltaStar)
  change
    2 * (n : Real) / (n : Real) ^ deltaStar <
      (roughCanonicalRealExceptionalRoughCutoff
        n deltaStar : Real) + 1 at hfloor
  rw [hquotient] at hfloor
  linarith

theorem one_le_roughCanonicalRealExceptionalRoughCutoff
    {n : Nat} {deltaStar : Real}
    (hn : 1 <= n) (hdelta : 0 <= deltaStar)
    (hdeltaOne : deltaStar <= 1) :
    1 <= roughCanonicalRealExceptionalRoughCutoff n deltaStar := by
  have hpower :=
    rpow_one_sub_le_roughCanonicalRealExceptionalRoughCutoff
      hn hdelta hdeltaOne
  have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hn
  have hone :
      (1 : Real) <= (n : Real) ^ (1 - deltaStar) :=
    Real.one_le_rpow hnOne (sub_nonneg.mpr hdeltaOne)
  exact_mod_cast hone.trans hpower

theorem yNat_le_roughCanonicalRealExceptionalRoughCutoff
    {n : Nat} {deltaStar : Real}
    (hn : 1 <= n) (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar <= 1 / 18) :
    yNat n <=
      roughCanonicalRealExceptionalRoughCutoff n deltaStar := by
  have hnReal : (0 : Real) < (n : Real) := by positivity
  have hnOne : (1 : Real) <= (n : Real) := by exact_mod_cast hn
  have hyFloor : (yNat n : Real) <= y n :=
    Nat.floor_le (y_pos (by omega)).le
  have hpowerCompare :
      y n <= (n : Real) ^ (1 - deltaStar) := by
    unfold y
    apply Real.rpow_le_rpow_of_exponent_le hnOne
    linarith
  have hcut :=
    rpow_one_sub_le_roughCanonicalRealExceptionalRoughCutoff
      hn hdelta (by linarith [hdeltaUpper])
  exact_mod_cast hyFloor.trans (hpowerCompare.trans hcut)

/-! ## Padded logarithmic coordinates -/



theorem roughCanonicalExceptional_common_padded_log_range
    {n : Nat} {deltaStar : Real}
    (hn : 1 < n) (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18)
    (hyTwo : (2 : Real) <= y n)
    (hLlarge :
      roughCanonicalExceptionalPaddedLogThreshold <= L n) :
    ∀ t ∈ Set.Icc
        (roughCanonicalRealExceptionalRoughCutoff n deltaStar : Real)
        ((3 * n : Nat) : Real),
      Real.log t / Real.log (yNat n : Real) ∈
        Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
  have hnPos : 0 < n := by omega
  have hnReal : (0 : Real) < (n : Real) := by positivity
  have hnOne : (1 : Real) <= (n : Real) := by
    exact_mod_cast (show 1 <= n by omega)
  have hLPos : 0 < L n := L_pos hn
  have hyNatTwo : 2 <= yNat n := Nat.le_floor hyTwo
  have hlogYPos : 0 < Real.log (yNat n : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < yNat n by omega))
  have hyGap := log_y_sub_log_yNat_bounds hnPos hyTwo
  have hlogYUpper :
      Real.log (yNat n : Real) <= (2 / 9 : Real) * L n := by
    rw [← log_y hnPos]
    linarith [hyGap.1]
  have hlogYLower :
      (2 / 9 : Real) * L n - Real.log 2 <=
        Real.log (yNat n : Real) := by
    rw [← log_y hnPos]
    linarith [hyGap.2]
  have hupperModel :
      Real.log 3 + L n <=
        (47 / 10 : Real) *
          ((2 / 9 : Real) * L n - Real.log 2) := by
    unfold roughCanonicalExceptionalPaddedLogThreshold at hLlarge
    nlinarith
  have hcutPower :=
    rpow_one_sub_le_roughCanonicalRealExceptionalRoughCutoff
      (show 1 <= n by omega) hdelta
      (by linarith [hdeltaUpper])
  intro t ht
  have hcutOne :=
    one_le_roughCanonicalRealExceptionalRoughCutoff
      (show 1 <= n by omega) hdelta
      (by linarith [hdeltaUpper])
  have hcutPosR :
      (0 : Real) <
        (roughCanonicalRealExceptionalRoughCutoff
          n deltaStar : Real) := by
    exact_mod_cast
      (show 0 <
        roughCanonicalRealExceptionalRoughCutoff n deltaStar by omega)
  have htPos : (0 : Real) < t := by
    exact hcutPosR.trans_le ht.1
  have hcutLeT :
      (roughCanonicalRealExceptionalRoughCutoff
        n deltaStar : Real) <= t := ht.1
  have hpowerLeT :
      (n : Real) ^ (1 - deltaStar) <= t :=
    hcutPower.trans hcutLeT
  have hlogLower :
      (1 - deltaStar) * L n <= Real.log t := by
    have hlog :=
      Real.log_le_log
        (Real.rpow_pos_of_pos hnReal (1 - deltaStar)) hpowerLeT
    rw [Real.log_rpow hnReal] at hlog
    simpa only [L] using hlog
  have hlower :
      (41 / 10 : Real) <=
        Real.log t / Real.log (yNat n : Real) := by
    apply (le_div_iff₀ hlogYPos).2
    have hcoefficient :
        (41 / 10 : Real) * Real.log (yNat n : Real) <=
          (41 / 45 : Real) * L n := by
      nlinarith [hlogYUpper]
    nlinarith [hcoefficient, hlogLower]
  have htThree : t <= ((3 * n : Nat) : Real) := ht.2
  have hlogThree :
      Real.log t <= Real.log 3 + L n := by
    calc
      Real.log t <=
          Real.log (((3 * n : Nat) : Real)) :=
        Real.log_le_log htPos htThree
      _ = Real.log ((3 : Real) * (n : Real)) := by
        norm_num
      _ = Real.log 3 + Real.log (n : Real) :=
        Real.log_mul (by norm_num) hnReal.ne'
      _ = Real.log 3 + L n := by rfl
  have hupper :
      Real.log t / Real.log (yNat n : Real) <=
        (47 / 10 : Real) := by
    apply (div_le_iff₀ hlogYPos).2
    calc
      Real.log t <= Real.log 3 + L n := hlogThree
      _ <= (47 / 10 : Real) *
          ((2 / 9 : Real) * L n - Real.log 2) := hupperModel
      _ <= (47 / 10 : Real) *
          Real.log (yNat n : Real) :=
        mul_le_mul_of_nonneg_left hlogYLower (by norm_num)
  exact ⟨hlower, hupper⟩

/-! ## Fifth-power chamber and the eventual common certificate -/

theorem three_mul_lt_yNat_succ_pow_five
    {n : Nat} (hn : 0 < n)
    (hpower : (3 : Real) < (n : Real) ^ (1 / 9 : Real)) :
    3 * n < (yNat n + 1) ^ 5 := by
  have hnReal : (0 : Real) < (n : Real) := by positivity
  have hmul :
      (3 : Real) * (n : Real) <
        (n : Real) * (n : Real) ^ (1 / 9 : Real) := by
    calc
      (3 : Real) * (n : Real) <
          (n : Real) ^ (1 / 9 : Real) * (n : Real) :=
        mul_lt_mul_of_pos_right hpower hnReal
      _ = (n : Real) * (n : Real) ^ (1 / 9 : Real) :=
        mul_comm _ _
  have hpowerIdentity :
      (n : Real) * (n : Real) ^ (1 / 9 : Real) = y n ^ 5 := by
    unfold y
    calc
      (n : Real) * (n : Real) ^ (1 / 9 : Real) =
          (n : Real) ^ (1 : Real) *
            (n : Real) ^ (1 / 9 : Real) := by rw [Real.rpow_one]
      _ = (n : Real) ^ ((1 : Real) + 1 / 9) :=
        (Real.rpow_add hnReal 1 (1 / 9)).symm
      _ = (n : Real) ^ ((2 / 9 : Real) * (5 : Nat)) := by norm_num
      _ = ((n : Real) ^ (2 / 9 : Real)) ^ 5 :=
        Real.rpow_mul_natCast hnReal.le (2 / 9) 5
  have hyFloor : y n < (yNat n : Real) + 1 :=
    Nat.lt_floor_add_one _
  have hyPow :
      y n ^ 5 < ((yNat n : Real) + 1) ^ 5 :=
    pow_lt_pow_left₀ hyFloor (y_pos hn).le (by norm_num)
  have hreal :
      (3 : Real) * (n : Real) <
        ((yNat n : Real) + 1) ^ 5 := by
    calc
      (3 : Real) * (n : Real) <
          (n : Real) * (n : Real) ^ (1 / 9 : Real) := hmul
      _ = y n ^ 5 := hpowerIdentity
      _ < ((yNat n : Real) + 1) ^ 5 := hyPow
  exact_mod_cast hreal

theorem roughCanonicalExceptionalCommonEndpointGeometry_of_bounds
    {n : Nat} {deltaStar : Real}
    (hn : 1 < n) (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18)
    (hyTwo : (2 : Real) <= y n)
    (hLlarge :
      roughCanonicalExceptionalPaddedLogThreshold <= L n)
    (hpower : (3 : Real) < (n : Real) ^ (1 / 9 : Real)) :
    RoughCanonicalExceptionalCommonEndpointGeometry n deltaStar := by
  refine
    { exceptional_floor_pos :=
        one_le_roughCanonicalRealExceptionalRoughCutoff
          (show 1 <= n by omega) hdelta
          (by linarith [hdeltaUpper])
      rough_cutoff_le_exceptional_floor :=
        yNat_le_roughCanonicalRealExceptionalRoughCutoff
          (show 1 <= n by omega) hdelta hdeltaUpper.le
      omega_cap :=
        three_mul_lt_yNat_succ_pow_five (by omega) hpower
      padded_log_range :=
        roughCanonicalExceptional_common_padded_log_range
          hn hdelta hdeltaUpper hyTwo hLlarge }

theorem eventually_roughCanonicalExceptionalCommonEndpointGeometry
    {deltaStar : Real} (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop,
      RoughCanonicalExceptionalCommonEndpointGeometry n deltaStar := by
  have hLTop : Tendsto L atTop atTop := by
    simpa only [L] using
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hyTop : Tendsto (fun n : Nat => y n) atTop atTop := by
    simpa only [y] using
      ((tendsto_rpow_atTop (by norm_num : (0 : Real) < 2 / 9)).comp
        tendsto_natCast_atTop_atTop)
  have hpowerTop :
      Tendsto (fun n : Nat => (n : Real) ^ (1 / 9 : Real))
        atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1 / 9)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [
      eventually_gt_atTop 1,
      hLTop.eventually
        (eventually_ge_atTop
          roughCanonicalExceptionalPaddedLogThreshold),
      hyTop.eventually (eventually_ge_atTop 2),
      hpowerTop.eventually (eventually_gt_atTop 3)]
      with n hn hL hy hpower
  exact
    roughCanonicalExceptionalCommonEndpointGeometry_of_bounds
      hn hdelta hdeltaUpper hy hL hpower

/-- Eventual simultaneous geometry for every core in the full exceptional
prefix.  This is the finite endpoint boundary used by both the deep prefix
and the positive cutoff band. -/
theorem
    eventually_roughCanonicalExceptional_threePhysicalIntervals_geometry_or_empty
    {K0 : Nat} {c deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop, forall b : Nat,
      b ∈ Finset.Icc 1
          (2 * tangentPaperExceptionalCutoff deltaStar n) ->
        (RoughCanonicalExceptionalPhysicalIntervalGeometry
            n deltaStar b
            (roughCanonicalExceptionalPhysicalLowerEndpoint
              n deltaStar b (2 * n))
            (roughCanonicalExceptionalPhysicalUpperEndpoint
              b (2 * n + upperTailLength c n)) ∨
          roughCanonicalExceptionalUpperPhysicalRoughInterval
              n (upperTailLength c n) deltaStar b = ∅) ∧
        (RoughCanonicalExceptionalPhysicalIntervalGeometry
            n deltaStar b
            (roughCanonicalExceptionalPhysicalLowerEndpoint n deltaStar b
              (2 * n - (K0 + 1) * upperTailLength c n))
            (roughCanonicalExceptionalPhysicalUpperEndpoint b (2 * n)) ∨
          roughCanonicalExceptionalHighPhysicalRoughInterval
              n (upperTailLength c n) (K0 + 1) deltaStar b = ∅) ∧
        (RoughCanonicalExceptionalPhysicalIntervalGeometry
            n deltaStar b
            (roughCanonicalExceptionalPhysicalLowerEndpoint
              n deltaStar b n)
            (roughCanonicalExceptionalPhysicalUpperEndpoint b
              (2 * n - (K0 + 1) * upperTailLength c n)) ∨
          roughCanonicalExceptionalBroadPhysicalRoughInterval
              n (upperTailLength c n) (K0 + 1) deltaStar b = ∅) := by
  filter_upwards [
      eventually_roughCanonicalExceptionalCommonEndpointGeometry
        hdelta hdeltaUpper,
      eventually_upperTailLength_le hc]
      with n hcommon htail
  intro b hb
  exact
    roughCanonicalExceptional_threePhysicalIntervals_geometry_or_empty
      hcommon hb htail

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalOrderedMixtureConnector -/
section


/-!
# Ordered four/five specialization on exceptional physical intervals

This file is the narrow analytic connector between the exact endpoint
geometry of the clipped exceptional intervals and the fully bounded ordered
four/five mixture theorem.

The padded logarithmic range has two roles.  It is the common-domain input
for the moving/fixed simplex identification, and its upper endpoint bounds
the log-log mass span.  Together with the eventual reciprocal-BV bound and
the unconditional endpoint PNT witness, this gives the ordered mixture
estimate with the fixed compact mass constant.

No arithmetic-to-rough transfer, paper-rate conversion, or kernel freezing
is claimed here.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PrimeBandQuadrature
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Elementary inputs for the compact mass theorem -/

theorem fourFiveReciprocalBVError_le_one_of_log_large
    {y : Nat}
    (hlogOne : 1 <= Real.log (y : Real))
    (hlogConstant :
      5 * fullReciprocalSumUniformConstant <=
        Real.log (y : Real)) :
    fourFiveReciprocalBVError y <= 1 := by
  have hlogPos : 0 < Real.log (y : Real) :=
    zero_lt_one.trans_le hlogOne
  have hlogLeCube :
      Real.log (y : Real) <= Real.log (y : Real) ^ 3 := by
    calc
      Real.log (y : Real) =
          Real.log (y : Real) * 1 := by ring
      _ <= Real.log (y : Real) * Real.log (y : Real) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (one_le_pow₀ (n := 2) hlogOne) hlogPos.le
      _ = Real.log (y : Real) ^ 3 := by ring
  unfold fourFiveReciprocalBVError
  exact
    (div_le_one (pow_pos hlogPos 3)).2
      (hlogConstant.trans hlogLeCube)

/-- The upper padded coordinate `4.7` is already strictly below the compact
mass cutoff `4.8`.  Thus the paper range bounds the complete log-log span
from the rough scale `y` to the upper endpoint `B`. -/
theorem
    fourFiveLogLogPrimitive_sub_le_log_twentyfour_fifths_of_paperRange
    {y A B : Nat}
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hrange : ∀ t ∈ Set.Icc (A : Real) (B : Real),
      fourFiveRealLogCoordinate y t ∈
        Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) :
    fourFiveLogLogPrimitive B - fourFiveLogLogPrimitive y <=
      Real.log ((24 : Real) / 5) := by
  have hyB : y <= B := hyA.trans hAB
  have hlogY : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hlogB : 0 < Real.log (B : Real) :=
    Real.log_pos
      (by exact_mod_cast (show 1 < B by omega))
  have hBmem : (B : Real) ∈ Set.Icc (A : Real) (B : Real) := by
    constructor
    · exact_mod_cast hAB
    · exact le_rfl
  have hcoordinate :=
    (hrange (B : Real) hBmem).2
  unfold fourFiveRealLogCoordinate at hcoordinate
  have hratioPos :
      0 < Real.log (B : Real) / Real.log (y : Real) :=
    div_pos hlogB hlogY
  have hratioUpper :
      Real.log (B : Real) / Real.log (y : Real) <=
        (24 : Real) / 5 :=
    hcoordinate.trans (by norm_num)
  unfold fourFiveLogLogPrimitive
  rw [← Real.log_div hlogB.ne' hlogY.ne']
  exact Real.log_le_log hratioPos hratioUpper

/-! ## Finite ordered analytic specialization -/

/-- The paper-range certificate removes both explicit mass hypotheses from
the fully bounded ordered theorem.  The reciprocal-BV smallness and the PNT
witness remain visible finite inputs. -/
theorem
    fourFiveOrderedPrimeMixtureEstimate_realEndpoint_compact_of_paperRange
    {y A B : Nat} {C X0 : Real}
    (hC : 0 < C) (hX0 : 3 <= X0) (hyX0 : X0 <= (y : Real))
    (hy : 2 <= y) (hyA : y <= A) (hAB : A <= B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= y)
    (herror : fourFiveReciprocalBVError y <= 1)
    (hrange : ∀ t ∈ Set.Icc (A : Real) (B : Real),
      fourFiveRealLogCoordinate y t ∈
        Set.Icc ((41 : Real) / 10) ((47 : Real) / 10))
    (hPNT : ∀ a b : Real, X0 <= a -> a <= b ->
      abs (((Nat.primeCounting ⌊b⌋₊ : Real) -
          (Nat.primeCounting ⌊a⌋₊ : Real)) -
          (∫ v in a..b, 1 / Real.log v)) <=
        3 * C * b / Real.log a ^ 5) :
    FourFiveOrderedPrimeMixtureEstimate y A B
      (fourFiveContinuumMixtureIntegralMain y A B)
      (fourFiveRealEndpointFullyBoundedAssemblyError C y A B
        fourFiveCompactReciprocalMass) := by
  have hyB : y <= B := hyA.trans hAB
  have hspan :=
    fourFiveLogLogPrimitive_sub_le_log_twentyfour_fifths_of_paperRange
      hy hyA hAB hrange
  have hmass :=
    fourFive_actual_and_continuum_mass_le_compact
      hcut hyB hspan herror
  exact
    fourFiveOrderedPrimeMixtureEstimate_realEndpoint_fullyBounded_mixtureIntegral
      hC hX0 hyX0 hy hyA hAB hcut hmass.1 hmass.2 hrange hPNT

/-! ## Eventual specialization to every certified exceptional interval -/

theorem roughCanonicalExceptional_yNat_tendsto_atTop :
    Tendsto yNat atTop atTop := by
  have hy : Tendsto (fun n : Nat => y n) atTop atTop := by
    simpa only [y] using
      ((tendsto_rpow_atTop (by norm_num : (0 : Real) < 2 / 9)).comp
        tendsto_natCast_atTop_atTop)
  exact tendsto_nat_floor_atTop.comp hy

theorem roughCanonicalExceptional_log_yNat_tendsto_atTop :
    Tendsto (fun n : Nat => Real.log (yNat n : Real))
      atTop atTop := by
  have hyReal :
      Tendsto (fun n : Nat => (yNat n : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      roughCanonicalExceptional_yNat_tendsto_atTop
  exact Real.tendsto_log_atTop.comp hyReal

/-- Uniform eventual ordered estimate for every nonempty clipped interval
represented by the exact exceptional endpoint geometry.  The constant is
the unconditional endpoint-PNT constant and is independent of the smooth
core and both interval endpoints. -/
theorem
    exists_eventually_roughCanonicalExceptionalPhysicalInterval_orderedMixtureEstimate
    {deltaStar : Real} :
    ∃ C : Real, 0 < C ∧
      ∀ᶠ n : Nat in atTop, ∀ b A B : Nat,
        RoughCanonicalExceptionalPhysicalIntervalGeometry
            n deltaStar b A B ->
          FourFiveOrderedPrimeMixtureEstimate (yNat n) A B
            (fourFiveContinuumMixtureIntegralMain (yNat n) A B)
            (fourFiveRealEndpointFullyBoundedAssemblyError
              C (yNat n) A B fourFiveCompactReciprocalMass) := by
  obtain ⟨C, hC, X0, hX0, hPNT⟩ :=
    exists_abs_fourFivePrimeCounting_sub_integral_inv_log_le
  refine ⟨C, hC, ?_⟩
  have hyReal :
      Tendsto (fun n : Nat => (yNat n : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      roughCanonicalExceptional_yNat_tendsto_atTop
  filter_upwards [
      roughCanonicalExceptional_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop fourFiveReciprocalBVSafeCutoff),
      hyReal.eventually (eventually_ge_atTop X0),
      roughCanonicalExceptional_log_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop 1),
      roughCanonicalExceptional_log_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop
          (5 * fullReciprocalSumUniformConstant))]
      with n hcut hyX0 hlogOne hlogConstant
  intro b A B hgeometry
  have hy : 2 <= yNat n :=
    fourFiveReciprocalBVSafeCutoff_ge_two.trans hcut
  have herror : fourFiveReciprocalBVError (yNat n) <= 1 :=
    fourFiveReciprocalBVError_le_one_of_log_large
      hlogOne hlogConstant
  have hrange :
      ∀ t ∈ Set.Icc (A : Real) (B : Real),
        fourFiveRealLogCoordinate (yNat n) t ∈
          Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
    simpa only [fourFiveRealLogCoordinate] using
      hgeometry.padded_log_range
  exact
    fourFiveOrderedPrimeMixtureEstimate_realEndpoint_compact_of_paperRange
      hC hX0 hyX0 hy hgeometry.rough_cutoff_le_lower
      hgeometry.lower_le_upper hcut herror hrange hPNT

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalFourFiveKernelVariation -/
section


/-!
# Discrete variation of the frozen four/five kernel

The periodic exceptional-core argument needs the prime-power variation of

`b ↦ K(log((2n)/b) / log(yNat n)) / b`.

This file proves that estimate from the already formalized uniform `C¹`
bound for `fourFiveContinuumMixtureKernel`.  The coordinate-range premise is
kept explicit: it is the elementary chamber geometry asserting that all
sampled logarithmic coordinates lie in the padded interval `[4.1,4.7]`.

No rough-number count or exceptional-core asymptotic is used here.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel

noncomputable section

namespace BankPaperRealization

/-! ## The literal frozen kernel -/





/-! ## Compact `C¹` control -/



/-! ## Coordinate increments -/





/-! ## Finite variation algebra -/



/-! ## The literal kernel variation -/





/-- There is one positive constant which supplies the required variation
bound for every positive dilation and every finite frozen core block whose
coordinates stay in the padded chamber. -/
theorem exists_roughCanonicalFourFiveFrozenKernelVariationConstant :
    ∃ Cvariation : Real, 0 < Cvariation ∧
      ∀ n D B : Nat,
        0 < n ->
        0 < D ->
        1 <= Real.log (yNat n : Real) ->
        (∀ m ∈ Finset.Icc 1 B,
          roughCanonicalFourFiveFrozenCoordinate n (D * m) ∈
            Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) ->
        roughCoreDiscreteVariation
            (fun m =>
              roughCanonicalFourFiveFrozenKernelWeight n (D * m)) B <=
          Cvariation / (D : Real) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_fourFiveContinuumMixtureKernel_uniform_C1_bound
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro n D B hn hD hlogY hcoordinate
  exact roughCoreDiscreteVariation_fourFiveFrozenKernelWeight_le
    hn hD hlogY hC.le hbound hcoordinate



end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveGeometryPrecursorConnector -/
section


/-!
# Geometry precursors for the signed exceptional four/five chamber

This file supplies the elementary eventual inputs which precede the six
interval estimates in the signed exceptional four/five chamber.

* The natural exceptional cutoff is eventually at most half of `yNat`.
* Every frozen coordinate with smooth core in the deep prefix belongs to
  the padded chamber `[4.1, 4.7]`.
* The five routine scalar fields of the chamber input are packaged together.

The coordinate result is obtained directly from the existing common endpoint
geometry.  No rough-counting estimate or kernel estimate is introduced here.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale
open Erdos390.Full.PaperPrimePowerTailRate

noncomputable section

namespace BankPaperRealization

/-! ## Separation of the natural exceptional cutoff from `yNat` -/

/-- The exponent gap `deltaStar < 1/18 < 1/5`, including the ceiling loss,
eventually places twice the natural exceptional cutoff below `yNat`. -/
theorem eventually_two_mul_tangentPaperExceptionalCutoff_le_yNat
    {deltaStar : Real} (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop,
      2 * tangentPaperExceptionalCutoff deltaStar n <= yNat n := by
  have hrootTop :
      Tendsto (fun n : Nat => (n : Real) ^ (1 / 10 : Real))
        atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [
      eventually_rpow_one_fifth_le_yNat,
      hrootTop.eventually (eventually_ge_atTop (3 : Real)),
      eventually_ge_atTop (1 : Nat)]
      with n hyNat hroot hn
  have hnOne : (1 : Real) <= (n : Real) := by
    exact_mod_cast hn
  have hdeltaTenth : deltaStar <= 1 / 10 := by
    linarith
  have hpowerDelta :
      (n : Real) ^ deltaStar <= (n : Real) ^ (1 / 10 : Real) :=
    Real.rpow_le_rpow_of_exponent_le hnOne hdeltaTenth
  have hcut :
      (tangentPaperExceptionalCutoff deltaStar n : Real) <
        (n : Real) ^ (1 / 10 : Real) + 1 := by
    calc
      (tangentPaperExceptionalCutoff deltaStar n : Real) <
          (n : Real) ^ deltaStar + 1 :=
        tangentPaperExceptionalCutoff_cast_lt_add_one deltaStar n
      _ <= (n : Real) ^ (1 / 10 : Real) + 1 :=
        add_le_add hpowerDelta le_rfl
  have hrootSq :
      ((n : Real) ^ (1 / 10 : Real)) ^ 2 =
        (n : Real) ^ (1 / 5 : Real) := by
    calc
      ((n : Real) ^ (1 / 10 : Real)) ^ 2 =
          (n : Real) ^ ((1 / 10 : Real) * (2 : Nat)) :=
        (Real.rpow_mul_natCast
          (Nat.cast_nonneg n) (1 / 10 : Real) 2).symm
      _ = (n : Real) ^ (1 / 5 : Real) := by norm_num
  have hreal :
      ((2 * tangentPaperExceptionalCutoff deltaStar n : Nat) : Real) <=
        (yNat n : Real) := by
    apply le_of_lt
    calc
      ((2 * tangentPaperExceptionalCutoff deltaStar n : Nat) : Real) =
          2 * (tangentPaperExceptionalCutoff deltaStar n : Real) := by
        norm_num
      _ < 2 * ((n : Real) ^ (1 / 10 : Real) + 1) :=
        mul_lt_mul_of_pos_left hcut (by norm_num)
      _ <= ((n : Real) ^ (1 / 10 : Real)) ^ 2 := by
        nlinarith
      _ = (n : Real) ^ (1 / 5 : Real) := hrootSq
      _ <= (yNat n : Real) := hyNat
  exact_mod_cast hreal

/-! ## Uniform padded coordinates on the deep prefix -/

/-- A positive smooth core at most half of the natural exceptional cutoff
has its frozen point inside the common padded endpoint chamber. -/
theorem roughCanonicalFourFiveFrozenCoordinate_mem_padded_of_deepCore
    {n b : Nat} {deltaStar : Real}
    (hn : 1 <= n) (hdelta : 0 <= deltaStar)
    (hcommon :
      RoughCanonicalExceptionalCommonEndpointGeometry n deltaStar)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2)) :
    roughCanonicalFourFiveFrozenCoordinate n b ∈
      Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
  have hbData := Finset.mem_Icc.mp hb
  have hbPosNat : 0 < b := by omega
  have hbPos : (0 : Real) < (b : Real) := by
    exact_mod_cast hbPosNat
  have hbOne : (1 : Real) <= (b : Real) := by
    exact_mod_cast hbData.1
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (show 0 < n by omega)
  have hnOne : (1 : Real) <= (n : Real) := by
    exact_mod_cast hn
  have hpowerPos : 0 < (n : Real) ^ deltaStar :=
    Real.rpow_pos_of_pos hnPos deltaStar
  have hpowerOne : 1 <= (n : Real) ^ deltaStar :=
    Real.one_le_rpow hnOne hdelta
  have hbTwoNat :
      2 * b <= tangentPaperExceptionalCutoff deltaStar n := by
    omega
  have hbTwo :
      (2 : Real) * (b : Real) <=
        (tangentPaperExceptionalCutoff deltaStar n : Real) := by
    exact_mod_cast hbTwoNat
  have hcutUpper :=
    tangentPaperExceptionalCutoff_cast_lt_add_one deltaStar n
  have hbPower : (b : Real) <= (n : Real) ^ deltaStar := by
    nlinarith
  have hfloor :
      (roughCanonicalRealExceptionalRoughCutoff n deltaStar : Real) <=
        2 * (n : Real) / (n : Real) ^ deltaStar := by
    unfold roughCanonicalRealExceptionalRoughCutoff
    exact
      Nat.floor_le
        (div_nonneg (by positivity) hpowerPos.le)
  have hlower :
      (roughCanonicalRealExceptionalRoughCutoff n deltaStar : Real) <=
        2 * (n : Real) / (b : Real) := by
    exact hfloor.trans
      (div_le_div_of_nonneg_left (by positivity) hbPos hbPower)
  have hdivTwo :
      2 * (n : Real) / (b : Real) <= 2 * (n : Real) := by
    have h :=
      div_le_div_of_nonneg_left
        (show 0 <= 2 * (n : Real) by positivity)
        (by norm_num : (0 : Real) < 1) hbOne
    simpa only [div_one] using h
  have hupper :
      2 * (n : Real) / (b : Real) <= ((3 * n : Nat) : Real) := by
    calc
      2 * (n : Real) / (b : Real) <= 2 * (n : Real) := hdivTwo
      _ <= 3 * (n : Real) := by
        nlinarith [show (0 : Real) <= (n : Real) from Nat.cast_nonneg n]
      _ = ((3 * n : Nat) : Real) := by norm_num
  have hrange :=
    hcommon.padded_log_range
      (2 * (n : Real) / (b : Real)) ⟨hlower, hupper⟩
  simpa only [roughCanonicalFourFiveFrozenCoordinate] using hrange

/-- Eventual simultaneous padded-coordinate geometry for every smooth core
in the complete deep prefix. -/
theorem
    eventually_roughCanonicalFourFiveFrozenCoordinate_mem_padded_of_deepCore
    {deltaStar : Real} (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop, ∀ b : Nat,
      b ∈ Finset.Icc 1
          (tangentPaperExceptionalCutoff deltaStar n / 2) ->
        roughCanonicalFourFiveFrozenCoordinate n b ∈
          Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
  filter_upwards [
      eventually_roughCanonicalExceptionalCommonEndpointGeometry
        hdelta hdeltaUpper,
      eventually_ge_atTop (1 : Nat)]
      with n hcommon hn
  intro b hb
  exact
    roughCanonicalFourFiveFrozenCoordinate_mem_padded_of_deepCore
      hn hdelta hcommon hb

/-! ## Routine chamber fields and the combined precursor -/



/-- All five routine scalar chamber fields hold simultaneously eventually. -/
theorem
    eventually_roughCanonicalSignedExceptionalFourFiveScalarBoundsAt
    (W : Nat) {deltaStar : Real}
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop,
      RoughCanonicalSignedExceptionalFourFiveScalarBoundsAt
        W n deltaStar := by
  have hLTop : Tendsto L atTop atTop := by
    simpa only [L] using
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [
      eventually_ge_atTop (2 : Nat),
      roughCanonicalExceptional_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop W),
      eventually_two_mul_tangentPaperExceptionalCutoff_le_yNat
        hdeltaUpper,
      hLTop.eventually (eventually_ge_atTop (1 : Real)),
      roughCanonicalExceptional_log_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop (1 : Real))]
      with n hn hhead hcut hL hlogY
  exact
    { n_two := hn
      head_le_yNat := hhead
      core_cutoff_le_yNat := hcut
      log_scale_one := hL
      log_yNat_one := hlogY }



/-- The stronger all-core coordinate statement directly supplies the
prime-power coordinate field used by the chamber input. -/
theorem
    RoughCanonicalSignedExceptionalFourFiveGeometryPrecursorAt.variation_coordinates
    {W n : Nat} {deltaStar : Real}
    (h :
      RoughCanonicalSignedExceptionalFourFiveGeometryPrecursorAt
        W n deltaStar) :
    ∀ p : Nat, p.Prime -> W < p ->
      ∀ k ∈ positiveExponents
          (tangentPaperExceptionalCutoff deltaStar n / 2),
        ∀ m ∈ Finset.Icc 1
            ((tangentPaperExceptionalCutoff deltaStar n / 2) / p ^ k),
          roughCanonicalFourFiveFrozenCoordinate n (p ^ k * m) ∈
            Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
  intro p hp _hpW k _hk m hm
  have hmData := Finset.mem_Icc.mp hm
  have hpower : 0 < p ^ k := pow_pos hp.pos k
  have hproductUpper :
      p ^ k * m <= tangentPaperExceptionalCutoff deltaStar n / 2 := by
    simpa only [Nat.mul_comm] using
      (Nat.le_div_iff_mul_le hpower).mp hmData.2
  exact
    h.deep_coordinates (p ^ k * m)
      (Finset.mem_Icc.mpr
        ⟨mul_pos hpower hmData.1, hproductUpper⟩)

/-- The complete elementary geometry precursor holds eventually. -/
theorem
    eventually_roughCanonicalSignedExceptionalFourFiveGeometryPrecursorAt
    (W : Nat) {deltaStar : Real}
    (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop,
      RoughCanonicalSignedExceptionalFourFiveGeometryPrecursorAt
        W n deltaStar := by
  filter_upwards [
      eventually_roughCanonicalSignedExceptionalFourFiveScalarBoundsAt
        W hdeltaUpper,
      eventually_roughCanonicalFourFiveFrozenCoordinate_mem_padded_of_deepCore
        hdelta hdeltaUpper]
      with n hscalar hcoordinates
  exact
    { scalar_bounds := hscalar
      deep_coordinates := hcoordinates }

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveChamberConnector -/
section


/-!
# Four/five chamber connector for the signed exceptional core

This file joins the four pieces which are already formalized separately.

* The ordered four/five estimate is converted to the paper rate on every
  certified exceptional physical interval.
* The continuum kernel is frozen at the literal coordinate
  `log((2n)/b) / log(yNat n)`.
* Natural quotient lengths are compared with the three ideal balanced
  lengths.
* Three frozen deep estimates and three positive cutoff estimates are
  assembled into the signed exceptional-core chamber.

The remaining input is deliberately exposed by
`RoughCanonicalSignedExceptionalFourFiveChamberInputAt`.  It consists of
the three interval estimates after the elementary displacement and clipping
budgets, together with the padded coordinate range for the prime-power
samples of the frozen kernel.  No unproved analytic assertion is hidden in
the connector.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PrimeBandQuadrature
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## The geometry-facing ordered-to-rough rate -/





theorem roughCanonicalFourFiveIntervalPaperRateConstant_nonneg
    {C : Real} (hC : 0 <= C) :
    0 <= roughCanonicalFourFiveIntervalPaperRateConstant C := by
  unfold roughCanonicalFourFiveIntervalPaperRateConstant
  have hassembly :
      0 <= fourFiveSignedCoreAssemblyLogCubeConstant C
        fourFiveCompactReciprocalMass :=
    fourFiveSignedCoreAssemblyLogCubeConstant_nonneg
      hC fourFiveCompactReciprocalMass_pos.le
  positivity

/-- Eventually the elementary repeated-prime loss is bounded by the same
log-cube scale as the four/five assembly error. -/
theorem eventually_log_yNat_cube_le_yNat :
    ∀ᶠ n : Nat in atTop,
      Real.log (yNat n : Real) ^ 3 <= (yNat n : Real) := by
  have hreal :
      Tendsto
        (fun x : Real =>
          Real.log x ^ (3 : Real) / x ^ (1 : Real))
        atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop
      (3 : Real) (by norm_num : (0 : Real) < 1)).tendsto_div_nhds_zero
  have hyReal :
      Tendsto (fun n : Nat => (yNat n : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      roughCanonicalExceptional_yNat_tendsto_atTop
  have hratio :
      Tendsto
        (fun n : Nat =>
          Real.log (yNat n : Real) ^ 3 / (yNat n : Real))
        atTop (nhds 0) := by
    simpa [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      hreal.comp hyReal
  have hratioOne :
      ∀ᶠ n : Nat in atTop,
        Real.log (yNat n : Real) ^ 3 / (yNat n : Real) <= 1 :=
    hratio.eventually
      (eventually_le_nhds (by norm_num : (0 : Real) < 1))
  filter_upwards [
      hratioOne,
      roughCanonicalExceptional_yNat_tendsto_atTop.eventually
        (eventually_gt_atTop 0)]
      with n hnRatio hyPos
  have hyRealPos : (0 : Real) < (yNat n : Real) := by
    exact_mod_cast hyPos
  have hproduct := (div_le_iff₀ hyRealPos).mp hnRatio
  simpa only [one_mul] using hproduct

/-- Finite conversion of one geometry-certified ordered estimate to the
paper's `Z/L^3` rough-counting rate. -/
theorem
    abs_roughCanonicalExceptionalPhysicalInterval_card_sub_mixtureIntegral_le_paperRate
    {n b A B : Nat} {deltaStar C : Real}
    (hn : 1 < n)
    (hC : 0 <= C)
    (hgeometry :
      RoughCanonicalExceptionalPhysicalIntervalGeometry
        n deltaStar b A B)
    (hcut : fourFiveReciprocalBVSafeCutoff <= yNat n)
    (hlogOne : 1 <= Real.log (yNat n : Real))
    (hlogLeY : Real.log (yNat n : Real) <= (yNat n : Real))
    (hlogCubeLeY :
      Real.log (yNat n : Real) ^ 3 <= (yNat n : Real))
    (hlogLower :
      (1 / 5 : Real) * L n <= Real.log (yNat n : Real))
    (hprimeMass :
      fourFivePrimeCoordinateReciprocalMass (yNat n) B <=
        fourFiveCompactReciprocalMass)
    (hordered :
      FourFiveOrderedPrimeMixtureEstimate (yNat n) A B
        (fourFiveContinuumMixtureIntegralMain (yNat n) A B)
        (fourFiveRealEndpointFullyBoundedAssemblyError
          C (yNat n) A B fourFiveCompactReciprocalMass)) :
    abs (((fourFiveRoughInterval (yNat n) A B).card : Real) -
        fourFiveContinuumMixtureIntegralMain (yNat n) A B) <=
      roughCanonicalFourFiveIntervalPaperRateConstant C *
        (roughCanonicalExceptionalPhysicalRateScale n b / L n ^ 3) := by
  have hinputs := hgeometry.counting_inputs
  have hy : 2 <= yNat n :=
    fourFiveReciprocalBVSafeCutoff_ge_two.trans hcut
  have hZ0 :
      0 <= roughCanonicalExceptionalPhysicalRateScale n b := by
    unfold roughCanonicalExceptionalPhysicalRateScale
    positivity
  have hL : 0 < L n := L_pos hn
  simpa only [
      roughCanonicalFourFiveIntervalPaperRateConstant,
      roughCanonicalExceptionalPhysicalRateScale] using
    (abs_fourFiveRoughInterval_card_sub_mixtureIntegral_le_paperRate
      (C := C) (M := fourFiveCompactReciprocalMass)
      (Z := roughCanonicalExceptionalPhysicalRateScale n b)
      (Lpaper := L n)
      hC fourFiveCompactReciprocalMass_pos.le
      hy hinputs.1 hinputs.2.1 hcut hinputs.2.2.1
      hinputs.2.2.2.1 hlogOne hlogLeY hlogCubeLeY
      hinputs.2.2.2.2.2 hZ0 hL hlogLower hprimeMass hordered)

/-- Uniform eventual rough-counting estimate for every certified exceptional
physical interval.  The constant is independent of `n`, the smooth core,
and both endpoints. -/
theorem
    exists_eventually_roughCanonicalExceptionalPhysicalInterval_paperRate
    {deltaStar : Real} :
    ∃ C : Real, 0 < C ∧
      ∀ᶠ n : Nat in atTop, ∀ b A B : Nat,
        RoughCanonicalExceptionalPhysicalIntervalGeometry
            n deltaStar b A B ->
          abs (((fourFiveRoughInterval (yNat n) A B).card : Real) -
              fourFiveContinuumMixtureIntegralMain (yNat n) A B) <=
            roughCanonicalFourFiveIntervalPaperRateConstant C *
              (roughCanonicalExceptionalPhysicalRateScale n b /
                L n ^ 3) := by
  obtain ⟨C, hC,
      horderedEventually⟩ :=
    exists_eventually_roughCanonicalExceptionalPhysicalInterval_orderedMixtureEstimate
      (deltaStar := deltaStar)
  refine ⟨C, hC, ?_⟩
  filter_upwards [
      horderedEventually,
      eventually_gt_atTop 1,
      roughCanonicalExceptional_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop fourFiveReciprocalBVSafeCutoff),
      roughCanonicalExceptional_log_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop 1),
      roughCanonicalExceptional_log_yNat_tendsto_atTop.eventually
        (eventually_ge_atTop
          (5 * fullReciprocalSumUniformConstant)),
      Erdos390.Full.FriableAsymptotic.eventually_one_fifth_L_le_log_yNat,
      eventually_log_yNat_cube_le_yNat]
      with n horderedAll hn hcut hlogOne hlogConstant
        hlogLower hlogCubeLeY
  intro b A B hgeometry
  have hy : 2 <= yNat n :=
    fourFiveReciprocalBVSafeCutoff_ge_two.trans hcut
  have hyRealPos : (0 : Real) < (yNat n : Real) := by
    exact_mod_cast (show 0 < yNat n by omega)
  have hlogLeY :
      Real.log (yNat n : Real) <= (yNat n : Real) := by
    have hlogSub :=
      Real.log_le_sub_one_of_pos hyRealPos
    linarith
  have herror :
      fourFiveReciprocalBVError (yNat n) <= 1 :=
    fourFiveReciprocalBVError_le_one_of_log_large
      hlogOne hlogConstant
  have hrange :
      ∀ t ∈ Set.Icc (A : Real) (B : Real),
        fourFiveRealLogCoordinate (yNat n) t ∈
          Set.Icc ((41 : Real) / 10) ((47 : Real) / 10) := by
    simpa only [fourFiveRealLogCoordinate] using
      hgeometry.padded_log_range
  have hspan :=
    fourFiveLogLogPrimitive_sub_le_log_twentyfour_fifths_of_paperRange
      hy hgeometry.rough_cutoff_le_lower
      hgeometry.lower_le_upper hrange
  have hmass :=
    fourFive_actual_and_continuum_mass_le_compact
      hcut
      (hgeometry.rough_cutoff_le_lower.trans
        hgeometry.lower_le_upper)
      hspan herror
  have hprimeMass :
      fourFivePrimeCoordinateReciprocalMass (yNat n) B <=
        fourFiveCompactReciprocalMass := by
    have hmassEq :
        fourFivePrimeCoordinateReciprocalMass (yNat n) B =
          ∑ p ∈ Finset.Ioc (yNat n) B,
            |fourFiveAnchoredReciprocalPrimeAtom (yNat n) p| := by
      unfold fourFivePrimeCoordinateReciprocalMass
        fourFivePrimeCoordinateBand
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      have hyp : yNat n < p := (Finset.mem_Ioc.mp hp).1
      by_cases hprime : p.Prime
      · have hinv : 0 <= ((p : Real)⁻¹) := by positivity
        simp [fourFiveAnchoredReciprocalPrimeAtom,
          fourFiveReciprocalPrimeAtom, hyp, hprime, one_div,
          abs_of_nonneg hinv]
      · simp [fourFiveAnchoredReciprocalPrimeAtom,
          fourFiveReciprocalPrimeAtom, hyp, hprime]
    calc
      fourFivePrimeCoordinateReciprocalMass (yNat n) B =
          ∑ p ∈ Finset.Ioc (yNat n) B,
            |fourFiveAnchoredReciprocalPrimeAtom (yNat n) p| := hmassEq
      _ <= fourFiveCompactReciprocalMass := hmass.1
  exact
    abs_roughCanonicalExceptionalPhysicalInterval_card_sub_mixtureIntegral_le_paperRate
      hn hC.le hgeometry hcut hlogOne hlogLeY hlogCubeLeY
      hlogLower hprimeMass
      (horderedAll b A B hgeometry)

/-! ## One-interval freezing and quotient normalization -/



/-- If clipping does not move the lower quotient endpoint, the literal
natural interval length differs from the ideal divided length by at most
one. -/
theorem
    abs_roughCanonicalExceptionalPhysicalEndpoint_length_sub_ideal_le_one
    {n b lo hi : Nat} {deltaStar : Real}
    (hb : 0 < b) (hlohi : lo <= hi)
    (hclip :
      roughCanonicalRealExceptionalRoughCutoff n deltaStar <= lo / b) :
    abs (((roughCanonicalExceptionalPhysicalUpperEndpoint b hi -
          roughCanonicalExceptionalPhysicalLowerEndpoint
            n deltaStar b lo : Nat) : Real) -
        ((hi - lo : Nat) : Real) / (b : Real)) <= 1 := by
  simpa only [
      roughCanonicalExceptionalPhysicalUpperEndpoint,
      roughCanonicalExceptionalPhysicalLowerEndpoint,
      max_eq_left hclip] using
    (abs_natQuotientIntervalLength_sub_realLength_le_one
      hb hlohi)



/-! ## Three-interval certificates -/





/-! ## Replacing the physical upper scale by `n/b` -/

theorem roughCanonicalExceptionalPhysicalRateScale_div_L_cube_add_one_le
    {n b : Nat} (hb : 0 < b) (hLone : 1 <= L n) :
    roughCanonicalExceptionalPhysicalRateScale n b / L n ^ 3 + 1 <=
      4 * ((n : Real) / ((b : Real) * L n ^ 3) + 1) := by
  have hbReal : (0 : Real) < (b : Real) := by exact_mod_cast hb
  have hL : 0 < L n := zero_lt_one.trans_le hLone
  have hscale :
      roughCanonicalExceptionalPhysicalRateScale n b <=
        3 * (n : Real) / (b : Real) + 1 := by
    unfold roughCanonicalExceptionalPhysicalRateScale
    rw [Nat.cast_add, Nat.cast_one]
    calc
      ((3 * n / b : Nat) : Real) + 1 <=
          ((3 * n : Nat) : Real) / (b : Real) + 1 :=
        add_le_add Nat.cast_div_le le_rfl
      _ = 3 * (n : Real) / (b : Real) + 1 := by
        have hcast :
            ((3 * n : Nat) : Real) =
              (3 : Real) * (n : Real) := by
          norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        exact congrArg
          (fun x : Real => x / (b : Real) + 1) hcast
  have hInv : 1 / L n ^ 3 <= 1 :=
    (div_le_one (pow_pos hL 3)).2 (one_le_pow₀ (n := 3) hLone)
  have hcore :
      0 <= (n : Real) / ((b : Real) * L n ^ 3) := by
    positivity
  calc
    roughCanonicalExceptionalPhysicalRateScale n b / L n ^ 3 + 1 <=
        (3 * (n : Real) / (b : Real) + 1) / L n ^ 3 + 1 :=
      add_le_add
        (div_le_div_of_nonneg_right hscale (pow_pos hL 3).le)
        le_rfl
    _ = 3 * ((n : Real) / ((b : Real) * L n ^ 3)) +
        1 / L n ^ 3 + 1 := by ring
    _ <= 4 * ((n : Real) / ((b : Real) * L n ^ 3) + 1) := by
      nlinarith

theorem roughCanonicalExceptionalPhysicalRateScale_div_L_sq_add_one_le
    {n b : Nat} (hb : 0 < b) (hLone : 1 <= L n) :
    roughCanonicalExceptionalPhysicalRateScale n b / L n ^ 2 + 1 <=
      4 * ((n : Real) / ((b : Real) * L n ^ 2) + 1) := by
  have hbReal : (0 : Real) < (b : Real) := by exact_mod_cast hb
  have hL : 0 < L n := zero_lt_one.trans_le hLone
  have hscale :
      roughCanonicalExceptionalPhysicalRateScale n b <=
        3 * (n : Real) / (b : Real) + 1 := by
    unfold roughCanonicalExceptionalPhysicalRateScale
    rw [Nat.cast_add, Nat.cast_one]
    calc
      ((3 * n / b : Nat) : Real) + 1 <=
          ((3 * n : Nat) : Real) / (b : Real) + 1 :=
        add_le_add Nat.cast_div_le le_rfl
      _ = 3 * (n : Real) / (b : Real) + 1 := by
        have hcast :
            ((3 * n : Nat) : Real) =
              (3 : Real) * (n : Real) := by
          norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        exact congrArg
          (fun x : Real => x / (b : Real) + 1) hcast
  have hInv : 1 / L n ^ 2 <= 1 :=
    (div_le_one (pow_pos hL 2)).2 (one_le_pow₀ (n := 2) hLone)
  have hcore :
      0 <= (n : Real) / ((b : Real) * L n ^ 2) := by
    positivity
  calc
    roughCanonicalExceptionalPhysicalRateScale n b / L n ^ 2 + 1 <=
        (3 * (n : Real) / (b : Real) + 1) / L n ^ 2 + 1 :=
      add_le_add
        (div_le_div_of_nonneg_right hscale (pow_pos hL 2).le)
        le_rfl
    _ = 3 * ((n : Real) / ((b : Real) * L n ^ 2)) +
        1 / L n ^ 2 + 1 := by ring
    _ <= 4 * ((n : Real) / ((b : Real) * L n ^ 2) + 1) := by
      nlinarith

/-! ## Signed deep and cutoff bounds -/







theorem roughCanonicalFourFiveDeepCoreConstant_nonneg
    {W K0 : Nat} {c beta Cplus Chigh Cbroad : Real}
    (hc : 0 <= c) (hplus : 0 <= Cplus)
    (hhigh : 0 <= Chigh) (hbroad : 0 <= Cbroad) :
    0 <= roughCanonicalFourFiveDeepCoreConstant
      W K0 c beta Cplus Chigh Cbroad := by
  unfold roughCanonicalFourFiveDeepCoreConstant
  have hK : (0 : Real) < ((K0 + 1 : Nat) : Real) := by positivity
  have hdensity : 0 < roughHeadDensity W := roughHeadDensity_pos W
  have halpha :
      0 <= roughBalancedAlphaConstant W K0 c beta := by
    unfold roughBalancedAlphaConstant
    positivity
  positivity

theorem roughCanonicalFourFiveCutoffCoreConstant_nonneg
    {W K0 : Nat} {c beta Cplus Chigh Cbroad : Real}
    (hc : 0 <= c) (hplus : 0 <= Cplus)
    (hhigh : 0 <= Chigh) (hbroad : 0 <= Cbroad) :
    0 <= roughCanonicalFourFiveCutoffCoreConstant
      W K0 c beta Cplus Chigh Cbroad := by
  unfold roughCanonicalFourFiveCutoffCoreConstant
  have hK : (0 : Real) < ((K0 + 1 : Nat) : Real) := by positivity
  have hdensity : 0 < roughHeadDensity W := roughHeadDensity_pos W
  have halpha :
      0 <= roughBalancedAlphaConstant W K0 c beta := by
    unfold roughBalancedAlphaConstant
    positivity
  positivity

/-- Three frozen ideal-length estimates give the deep signed-core error at
the exact rate required by the core-first chamber. -/
theorem
    abs_roughCanonicalFourFiveSignedExceptionalCoreError_le_paperRate
    {W K0 n b : Nat} {c deltaStar beta : Real}
    {Cplus Chigh Cbroad : Real}
    (hc : 0 < c) (hn : 2 <= n)
    (hWy : W <= yNat n)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hcutY :
      2 * tangentPaperExceptionalCutoff deltaStar n <= yNat n)
    (hLone : 1 <= L n)
    (hCplus : 0 <= Cplus) (hChigh : 0 <= Chigh)
    (hCbroad : 0 <= Cbroad)
    (hestimate :
      RoughCanonicalSignedExceptionalDeepIntervalEstimate
        K0 n b c deltaStar Cplus Chigh Cbroad) :
    abs (roughCanonicalFourFiveSignedExceptionalCoreError
        W K0 n b c deltaStar beta) <=
      roughCanonicalFourFiveDeepCoreConstant
          W K0 c beta Cplus Chigh Cbroad *
        ((n : Real) / ((b : Real) * L n ^ 3) + 1) := by
  have hbPos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hrateNonneg :
      0 <= roughCanonicalExceptionalPhysicalRateScale n b := by
    unfold roughCanonicalExceptionalPhysicalRateScale
    exact_mod_cast (Nat.zero_le (3 * n / b + 1))
  have hmass :=
    roughCanonicalSignedExceptionalCoreMass_paper_K0_succ_eq_threePhysicalIntervals
      (W := W) (n := n) (K0 := K0) (b := b)
      (c := c) (deltaStar := deltaStar) (beta := beta)
      (by omega) hWy hb hcutY
  have hbalanced :=
    abs_balanced_three_interval_sub_periodic_frozen_le_paperRate
      (W := W) (K0 := K0) (n := n) (b := b)
      (c := c) (beta := beta)
      (kernelValue :=
        fourFiveContinuumMixtureKernel
          (roughCanonicalFourFiveFrozenCoordinate n b))
      (Nplus :=
        ((roughCanonicalExceptionalUpperPhysicalRoughInterval
          n (upperTailLength c n) deltaStar b).card : Real))
      (Nhigh :=
        ((roughCanonicalExceptionalHighPhysicalRoughInterval
          n (upperTailLength c n) (K0 + 1) deltaStar b).card : Real))
      (Nbroad :=
        ((roughCanonicalExceptionalBroadPhysicalRoughInterval
          n (upperTailLength c n) (K0 + 1) deltaStar b).card : Real))
      (Cplus := Cplus) (Chigh := Chigh) (Cbroad := Cbroad)
      (Z := roughCanonicalExceptionalPhysicalRateScale n b)
      hc hn hLone hrateNonneg
      hestimate.upper hestimate.high hestimate.broad
      hCplus hChigh hCbroad
  have hraw :
      abs (roughCanonicalFourFiveSignedExceptionalCoreError
          W K0 n b c deltaStar beta) <=
        (Cplus +
          roughBalancedAlphaConstant W K0 c beta * Chigh +
          abs beta * Cbroad) *
            (roughCanonicalExceptionalPhysicalRateScale n b /
              L n ^ 3 + 1) := by
    unfold roughCanonicalFourFiveSignedExceptionalCoreError
    rw [hmass, roughCanonicalFourFiveFrozenKernelWeight,
      if_neg (Nat.ne_of_gt hbPos)]
    by_cases hcop : Nat.Coprime b (roughHeadModulus W)
    · simp_rw [if_pos hcop] at hbalanced ⊢
      convert hbalanced using 1; ring
    · simp_rw [if_neg hcop] at hbalanced ⊢
      convert hbalanced using 1; ring
  have hcoefficient :
      0 <= Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        abs beta * Cbroad := by
    have halpha :=
      roughBalancedAlphaConstant_nonneg W K0
        (beta := beta) hc
    positivity
  have hscale :=
    roughCanonicalExceptionalPhysicalRateScale_div_L_cube_add_one_le
      hbPos hLone
  calc
    abs (roughCanonicalFourFiveSignedExceptionalCoreError
        W K0 n b c deltaStar beta) <=
      (Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        abs beta * Cbroad) *
          (roughCanonicalExceptionalPhysicalRateScale n b /
            L n ^ 3 + 1) := hraw
    _ <=
      (Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        abs beta * Cbroad) *
          (4 * ((n : Real) / ((b : Real) * L n ^ 3) + 1)) :=
      mul_le_mul_of_nonneg_left hscale hcoefficient
    _ =
      roughCanonicalFourFiveDeepCoreConstant
          W K0 c beta Cplus Chigh Cbroad *
        ((n : Real) / ((b : Real) * L n ^ 3) + 1) := by
      unfold roughCanonicalFourFiveDeepCoreConstant
      ring

/-- Three positive cutoff-band estimates give the cutoff clause required
by the core-first chamber. -/
theorem
    abs_roughCanonicalSignedExceptionalCoreMass_le_cutoffPaperRate
    {W K0 n b : Nat} {c deltaStar beta : Real}
    {Cplus Chigh Cbroad : Real}
    (hc : 0 < c) (hn : 2 <= n)
    (hWy : W <= yNat n)
    (hb : b ∈ Finset.Icc 1
      (2 * tangentPaperExceptionalCutoff deltaStar n))
    (hcutY :
      2 * tangentPaperExceptionalCutoff deltaStar n <= yNat n)
    (hLone : 1 <= L n)
    (hCplus : 0 <= Cplus) (hChigh : 0 <= Chigh)
    (hCbroad : 0 <= Cbroad)
    (hestimate :
      RoughCanonicalSignedExceptionalCutoffIntervalEstimate
        K0 n b c deltaStar Cplus Chigh Cbroad) :
    abs (roughCanonicalSignedExceptionalCoreMass
        n (upperTailLength c n) (K0 + 1) deltaStar
        (roughHeadCompatibleRawWeight
          W n (upperTailLength c n) (K0 + 1)
          (roughHeadBalancedAlpha
            W n (upperTailLength c n) (K0 + 1) beta (L n))
          beta (L n)) b) <=
      roughCanonicalFourFiveCutoffCoreConstant
          W K0 c beta Cplus Chigh Cbroad *
        ((n : Real) / ((b : Real) * L n ^ 2) + 1) := by
  have hbPos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hmass :=
    roughCanonicalSignedExceptionalCoreMass_paper_K0_succ_eq_threePhysicalIntervals
      (W := W) (n := n) (K0 := K0) (b := b)
      (c := c) (deltaStar := deltaStar) (beta := beta)
      (by omega) hWy hb hcutY
  have hbalanced :=
    abs_balanced_three_interval_cutoff_le_paperRate
      (W := W) (K0 := K0) (n := n) (b := b)
      (c := c) (beta := beta)
      (Nplus :=
        ((roughCanonicalExceptionalUpperPhysicalRoughInterval
          n (upperTailLength c n) deltaStar b).card : Real))
      (Nhigh :=
        ((roughCanonicalExceptionalHighPhysicalRoughInterval
          n (upperTailLength c n) (K0 + 1) deltaStar b).card : Real))
      (Nbroad :=
        ((roughCanonicalExceptionalBroadPhysicalRoughInterval
          n (upperTailLength c n) (K0 + 1) deltaStar b).card : Real))
      (Cplus := Cplus) (Chigh := Chigh) (Cbroad := Cbroad)
      (Z := roughCanonicalExceptionalPhysicalRateScale n b)
      hc hn hLone (by
        unfold roughCanonicalExceptionalPhysicalRateScale
        exact Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hestimate.upper hestimate.high hestimate.broad
      hCplus hChigh hCbroad
  have hraw :
      abs (roughCanonicalSignedExceptionalCoreMass
          n (upperTailLength c n) (K0 + 1) deltaStar
          (roughHeadCompatibleRawWeight
            W n (upperTailLength c n) (K0 + 1)
            (roughHeadBalancedAlpha
              W n (upperTailLength c n) (K0 + 1) beta (L n))
            beta (L n)) b) <=
        (Cplus +
          roughBalancedAlphaConstant W K0 c beta * Chigh +
          abs beta * Cbroad) *
            (roughCanonicalExceptionalPhysicalRateScale n b /
              L n ^ 2 + 1) := by
    rw [hmass]
    by_cases hcop : Nat.Coprime b (roughHeadModulus W)
    · simpa only [if_pos hcop, one_mul] using hbalanced
    · simpa only [if_neg hcop, zero_mul, add_zero, sub_zero] using hbalanced
  have hcoefficient :
      0 <= Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        abs beta * Cbroad := by
    have halpha :=
      roughBalancedAlphaConstant_nonneg W K0
        (beta := beta) hc
    positivity
  have hscale :=
    roughCanonicalExceptionalPhysicalRateScale_div_L_sq_add_one_le
      hbPos hLone
  calc
    _ <=
      (Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        abs beta * Cbroad) *
          (roughCanonicalExceptionalPhysicalRateScale n b /
            L n ^ 2 + 1) := hraw
    _ <=
      (Cplus +
        roughBalancedAlphaConstant W K0 c beta * Chigh +
        abs beta * Cbroad) *
          (4 * ((n : Real) / ((b : Real) * L n ^ 2) + 1)) :=
      mul_le_mul_of_nonneg_left hscale hcoefficient
    _ =
      roughCanonicalFourFiveCutoffCoreConstant
          W K0 c beta Cplus Chigh Cbroad *
        ((n : Real) / ((b : Real) * L n ^ 2) + 1) := by
      unfold roughCanonicalFourFiveCutoffCoreConstant
      ring

/-! ## Exact remaining chamber input -/





/-! ## Chamber and final residual assembly -/

/-- One finite remaining-input certificate, together with the already
proved uniform kernel variation theorem, gives the complete isolated
core-first chamber. -/
theorem
    roughCanonicalSignedExceptionalCoreChamberEstimate_of_fourFiveInput
    {W K0 n : Nat} {c deltaStar beta : Real}
    {deepPlus deepHigh deepBroad
      cutoffPlus cutoffHigh cutoffBroad Cvariation : Real}
    (hc : 0 < c)
    (hdeepPlus : 0 <= deepPlus) (hdeepHigh : 0 <= deepHigh)
    (hdeepBroad : 0 <= deepBroad)
    (hcutoffPlus : 0 <= cutoffPlus)
    (hcutoffHigh : 0 <= cutoffHigh)
    (hcutoffBroad : 0 <= cutoffBroad)
    (hinput :
      RoughCanonicalSignedExceptionalFourFiveChamberInputAt
        W K0 n c deltaStar
        deepPlus deepHigh deepBroad
        cutoffPlus cutoffHigh cutoffBroad)
    (hvariation :
      ∀ n D B : Nat,
        0 < n ->
        0 < D ->
        1 <= Real.log (yNat n : Real) ->
        (∀ m ∈ Finset.Icc 1 B,
          roughCanonicalFourFiveFrozenCoordinate n (D * m) ∈
            Set.Icc ((41 : Real) / 10) ((47 : Real) / 10)) ->
        roughCoreDiscreteVariation
            (fun m =>
              roughCanonicalFourFiveFrozenKernelWeight n (D * m)) B <=
          Cvariation / (D : Real)) :
    RoughCanonicalSignedExceptionalCoreChamberEstimate
      W n (upperTailLength c n) (K0 + 1) deltaStar
      (roughHeadCompatibleRawWeight
        W n (upperTailLength c n) (K0 + 1)
        (roughHeadBalancedAlpha
          W n (upperTailLength c n) (K0 + 1) beta (L n))
        beta (L n))
      (roughCanonicalFourFiveFrozenKernelWeight n)
      (roughCanonicalFourFiveSignedExceptionalCoreError
        W K0 n · c deltaStar beta)
      (roughCanonicalFourFiveDeepCoreConstant
        W K0 c beta deepPlus deepHigh deepBroad)
      (roughCanonicalFourFiveCutoffCoreConstant
        W K0 c beta cutoffPlus cutoffHigh cutoffBroad)
      Cvariation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    unfold roughCanonicalFourFiveSignedExceptionalCoreError
    ring
  · intro b hb
    have hbData :
        b ∈ Finset.Icc 1
          (tangentPaperExceptionalCutoff deltaStar n / 2) := by
      simpa only [roughCanonicalExceptionalDeepCoreSet] using hb
    have hbPrefix :
        b ∈ Finset.Icc 1
          (2 * tangentPaperExceptionalCutoff deltaStar n) := by
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hbData).1, by
          have := (Finset.mem_Icc.mp hbData).2
          omega⟩
    exact
      abs_roughCanonicalFourFiveSignedExceptionalCoreError_le_paperRate
        hc hinput.n_two hinput.head_le_yNat hbPrefix
        hinput.core_cutoff_le_yNat hinput.log_scale_one
        hdeepPlus hdeepHigh hdeepBroad
        (hinput.deep_intervals b hb)
  · intro b hb
    have hbData :
        b ∈ Finset.Ioc
          (tangentPaperExceptionalCutoff deltaStar n / 2)
          (2 * tangentPaperExceptionalCutoff deltaStar n) := by
      simpa only [roughCanonicalExceptionalCutoffCoreSet] using hb
    have hbPrefix :
        b ∈ Finset.Icc 1
          (2 * tangentPaperExceptionalCutoff deltaStar n) := by
      exact Finset.mem_Icc.mpr
        ⟨by
          have := (Finset.mem_Ioc.mp hbData).1
          omega,
        (Finset.mem_Ioc.mp hbData).2⟩
    exact
      abs_roughCanonicalSignedExceptionalCoreMass_le_cutoffPaperRate
        hc hinput.n_two hinput.head_le_yNat hbPrefix
        hinput.core_cutoff_le_yNat hinput.log_scale_one
        hcutoffPlus hcutoffHigh hcutoffBroad
        (hinput.cutoff_intervals b hb)
  · intro p hp hWp k hk
    exact
      hvariation n (p ^ k)
        ((tangentPaperExceptionalCutoff deltaStar n / 2) / p ^ k)
        (lt_of_lt_of_le (by norm_num) hinput.n_two)
        (pow_pos hp.pos k) hinput.log_yNat_one
        (hinput.variation_coordinates p hp hWp k hk)

/-- The remaining interval input produces a fixed variation constant and an
eventual isolated chamber. -/
theorem
    exists_roughCanonicalSignedExceptionalCoreChamberEventually_of_fourFiveInputs
    {W K0 : Nat} {c deltaStar beta : Real}
    {deepPlus deepHigh deepBroad
      cutoffPlus cutoffHigh cutoffBroad : Real}
    (hc : 0 < c)
    (hdeepPlus : 0 <= deepPlus) (hdeepHigh : 0 <= deepHigh)
    (hdeepBroad : 0 <= deepBroad)
    (hcutoffPlus : 0 <= cutoffPlus)
    (hcutoffHigh : 0 <= cutoffHigh)
    (hcutoffBroad : 0 <= cutoffBroad)
    (hinputs :
      RoughCanonicalSignedExceptionalFourFiveRemainingInputs
        W K0 c deltaStar
        deepPlus deepHigh deepBroad
        cutoffPlus cutoffHigh cutoffBroad) :
    ∃ Cvariation : Real, 0 < Cvariation ∧
      RoughCanonicalSignedExceptionalCoreChamberEventually
        W (K0 + 1) c deltaStar beta
        (roughCanonicalFourFiveDeepCoreConstant
          W K0 c beta deepPlus deepHigh deepBroad)
        (roughCanonicalFourFiveCutoffCoreConstant
          W K0 c beta cutoffPlus cutoffHigh cutoffBroad)
        Cvariation := by
  obtain ⟨Cvariation, hCvariation, hvariation⟩ :=
    exists_roughCanonicalFourFiveFrozenKernelVariationConstant
  refine ⟨Cvariation, hCvariation, ?_⟩
  unfold RoughCanonicalSignedExceptionalCoreChamberEventually
  unfold RoughCanonicalSignedExceptionalFourFiveRemainingInputs at hinputs
  filter_upwards [hinputs] with n hinput
  refine ⟨roughCanonicalFourFiveFrozenKernelWeight n,
    (roughCanonicalFourFiveSignedExceptionalCoreError
      W K0 n · c deltaStar beta), ?_⟩
  exact
    roughCanonicalSignedExceptionalCoreChamberEstimate_of_fourFiveInput
      hc hdeepPlus hdeepHigh hdeepBroad
      hcutoffPlus hcutoffHigh hcutoffBroad hinput hvariation

/-- Final conditional closure: once the explicitly named six interval
estimates and coordinate geometry are supplied, the existing core-first
ledger gives the strict signed exceptional residual bound. -/
theorem
    exists_eventually_roughCanonicalSignedExceptionalResidualBound_of_fourFiveInputs
    {W K0 : Nat} {c deltaStar beta : Real}
    {deepPlus deepHigh deepBroad
      cutoffPlus cutoffHigh cutoffBroad : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18)
    (hdeepPlus : 0 <= deepPlus) (hdeepHigh : 0 <= deepHigh)
    (hdeepBroad : 0 <= deepBroad)
    (hcutoffPlus : 0 <= cutoffPlus)
    (hcutoffHigh : 0 <= cutoffHigh)
    (hcutoffBroad : 0 <= cutoffBroad)
    (hinputs :
      RoughCanonicalSignedExceptionalFourFiveRemainingInputs
        W K0 c deltaStar
        deepPlus deepHigh deepBroad
        cutoffPlus cutoffHigh cutoffBroad) :
    ∃ Cvariation : Real, 0 < Cvariation ∧
      ∀ᶠ n : Nat in atTop, ∀ p : Nat,
        p.Prime -> W < p -> p <= yNat n ->
        RoughCanonicalSignedExceptionalResidualBound
          n (upperTailLength c n) (K0 + 1) deltaStar
          (roughHeadCompatibleRawWeight
            W n (upperTailLength c n) (K0 + 1)
            (roughHeadBalancedAlpha
              W n (upperTailLength c n) (K0 + 1) beta (L n))
            beta (L n))
          p
          (roughCanonicalSignedExceptionalCoreBoundConstant
            W c deltaStar
            (roughCanonicalFourFiveDeepCoreConstant
              W K0 c beta deepPlus deepHigh deepBroad)
            (roughCanonicalFourFiveCutoffCoreConstant
              W K0 c beta cutoffPlus cutoffHigh cutoffBroad)
            Cvariation *
              secondOrderScale n / ((p : Real) * L n)) := by
  obtain ⟨Cvariation, hCvariation, hchamber⟩ :=
    exists_roughCanonicalSignedExceptionalCoreChamberEventually_of_fourFiveInputs
      hc hdeepPlus hdeepHigh hdeepBroad
      hcutoffPlus hcutoffHigh hcutoffBroad hinputs
  refine ⟨Cvariation, hCvariation, ?_⟩
  exact
    eventually_roughCanonicalSignedExceptionalResidualBound_of_coreChamber
      hc hdelta hdeltaUpper
      (roughCanonicalFourFiveDeepCoreConstant_nonneg
        hc.le hdeepPlus hdeepHigh hdeepBroad)
      (roughCanonicalFourFiveCutoffCoreConstant_nonneg
        hc.le hcutoffPlus hcutoffHigh hcutoffBroad)
      hCvariation.le hchamber

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveDeepDisplacementConnector -/
section


/-!
# Frozen-coordinate displacement on the deep exceptional core

This file isolates the displacement input used when the continuum mixture
kernel is frozen at

`log((2n)/b) / log(yNat n)`.

Natural quotient rounding contributes one unit at each lower endpoint.
On the deep prefix, the existing bound
`tangentPaperExceptionalCutoff <= n / L^2` absorbs that unit.  The upper and
high intervals then have displacement `O(1/L^2)`, while the broad interval
has displacement `O(1/L)`.

Only endpoint arithmetic and previously proved scale bounds occur here.
No interval count and no clipping-length estimate is asserted.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## A normalized logarithmic displacement lemma -/

/-- If `t` is at least `s/R` and differs from `s` by at most `E`, then the
normalized logarithmic coordinates differ by at most
`R*E/(s*log y)`. -/
theorem abs_normalizedLog_sub_le_of_div_le_and_abs_sub_le
    {y : Nat} {s t R E : Real}
    (hlog : 0 < Real.log (y : Real))
    (hs : 0 < s) (hR : 1 <= R) (hE : 0 <= E)
    (htLower : s / R <= t)
    (hdistance : abs (t - s) <= E) :
    abs (Real.log t / Real.log (y : Real) -
        Real.log s / Real.log (y : Real)) <=
      R * E / (s * Real.log (y : Real)) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have htPos : 0 < t :=
    (div_pos hs hRpos).trans_le htLower
  have hlogAbs :
      abs (Real.log t - Real.log s) <= R * E / s := by
    by_cases hts : t <= s
    · have hlogTS : Real.log t <= Real.log s :=
        Real.log_le_log htPos hts
      have hgap : s - t <= E := by
        calc
          s - t <= abs (s - t) := le_abs_self _
          _ = abs (t - s) := abs_sub_comm _ _
          _ <= E := hdistance
      have hsRt : s <= t * R :=
        (div_le_iff₀ hRpos).mp htLower
      have hgapRatio :
          (s - t) / t <= R * E / s := by
        apply (div_le_div_iff₀ htPos hs).2
        calc
          (s - t) * s <= E * s :=
            mul_le_mul_of_nonneg_right hgap hs.le
          _ <= E * (t * R) :=
            mul_le_mul_of_nonneg_left hsRt hE
          _ = (R * E) * t := by ring
      rw [abs_of_nonpos (sub_nonpos.mpr hlogTS), neg_sub]
      calc
        Real.log s - Real.log t = Real.log (s / t) :=
          (Real.log_div hs.ne' htPos.ne').symm
        _ <= s / t - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hs htPos)
        _ = (s - t) / t := by
          field_simp [htPos.ne']
        _ <= R * E / s := hgapRatio
    · have hst : s <= t := le_of_not_ge hts
      have hlogST : Real.log s <= Real.log t :=
        Real.log_le_log hs hst
      have hgap : t - s <= E := by
        exact (le_abs_self (t - s)).trans hdistance
      have hscaleE : E <= R * E := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hR) hE]
      rw [abs_of_nonneg (sub_nonneg.mpr hlogST)]
      calc
        Real.log t - Real.log s = Real.log (t / s) :=
          (Real.log_div htPos.ne' hs.ne').symm
        _ <= t / s - 1 :=
          Real.log_le_sub_one_of_pos (div_pos htPos hs)
        _ = (t - s) / s := by
          field_simp [hs.ne']
        _ <= E / s :=
          div_le_div_of_nonneg_right hgap hs.le
        _ <= (R * E) / s :=
          div_le_div_of_nonneg_right hscaleE hs.le
  rw [← sub_div, abs_div, abs_of_pos hlog]
  calc
    abs (Real.log t - Real.log s) / Real.log (y : Real) <=
        (R * E / s) / Real.log (y : Real) :=
      div_le_div_of_nonneg_right hlogAbs hlog.le
    _ = R * E / (s * Real.log (y : Real)) := by ring

/-! ## Fixed rate constants -/







theorem roughCanonicalFourFiveDeepUpperDisplacementConstant_nonneg
    {c : Real} (hc : 0 <= c) :
    0 <= roughCanonicalFourFiveDeepUpperDisplacementConstant c := by
  unfold roughCanonicalFourFiveDeepUpperDisplacementConstant
  positivity

theorem roughCanonicalFourFiveDeepHighDisplacementConstant_nonneg
    (K0 : Nat) {c : Real} (hc : 0 <= c) :
    0 <= roughCanonicalFourFiveDeepHighDisplacementConstant K0 c := by
  unfold roughCanonicalFourFiveDeepHighDisplacementConstant
  positivity

theorem roughCanonicalFourFiveDeepBroadDisplacementConstant_pos :
    0 < roughCanonicalFourFiveDeepBroadDisplacementConstant := by
  unfold roughCanonicalFourFiveDeepBroadDisplacementConstant
  norm_num

/-! ## Elementary deep-prefix scale reductions -/

private theorem deepCore_cast_le_self_div_two_L_sq
    {n b : Nat} {deltaStar : Real}
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2))
    (hcutoff :
      (tangentPaperExceptionalCutoff deltaStar n : Real) <=
        (n : Real) / L n ^ 2) :
    (b : Real) <= (n : Real) / (2 * L n ^ 2) := by
  have hbData := Finset.mem_Icc.mp hb
  have hbTwoNat :
      2 * b <= tangentPaperExceptionalCutoff deltaStar n := by
    omega
  have hbTwo :
      (2 : Real) * (b : Real) <=
        (tangentPaperExceptionalCutoff deltaStar n : Real) := by
    exact_mod_cast hbTwoNat
  calc
    (b : Real) = (2 * (b : Real)) / 2 := by ring
    _ <= (tangentPaperExceptionalCutoff deltaStar n : Real) / 2 :=
      div_le_div_of_nonneg_right hbTwo (by norm_num)
    _ <= ((n : Real) / L n ^ 2) / 2 :=
      div_le_div_of_nonneg_right hcutoff (by norm_num)
    _ = (n : Real) / (2 * L n ^ 2) := by ring

private theorem deepCore_cast_le_self_div_two
    {n b : Nat} {deltaStar : Real}
    (hLone : 1 <= L n)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2))
    (hcutoff :
      (tangentPaperExceptionalCutoff deltaStar n : Real) <=
        (n : Real) / L n ^ 2) :
    (b : Real) <= (n : Real) / 2 := by
  have hbScale :=
    deepCore_cast_le_self_div_two_L_sq hb hcutoff
  have hLsq : 1 <= L n ^ 2 :=
    one_le_pow₀ (n := 2) hLone
  calc
    (b : Real) <= (n : Real) / (2 * L n ^ 2) := hbScale
    _ <= (n : Real) / 2 := by
      exact
        div_le_div_of_nonneg_left
          (Nat.cast_nonneg n) (by norm_num)
          (by nlinarith : (2 : Real) <= 2 * L n ^ 2)

private theorem short_displacement_scale
    {n : Nat} {H B a : Real}
    (hn : 0 < n) (ha : 0 <= a)
    (hLone : 1 <= L n)
    (hlogLower :
      (1 / 5 : Real) * L n <= Real.log (yNat n : Real))
    (_hH : 0 <= H)
    (hHupper : H <= 2 * a * (n : Real) / L n)
    (_hB : 0 <= B)
    (hBupper : B <= (n : Real) / (2 * L n ^ 2)) :
    ((H + B) / (n : Real)) *
        (1 / Real.log (yNat n : Real)) <=
      15 * (a + 1) / L n ^ 2 := by
  have hnReal : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have hL : 0 < L n := zero_lt_one.trans_le hLone
  have hlog : 0 < Real.log (yNat n : Real) :=
    (mul_pos (by norm_num) hL).trans_le hlogLower
  have hHratio :
      H / (n : Real) <= 2 * a / L n := by
    calc
      H / (n : Real) <=
          (2 * a * (n : Real) / L n) / (n : Real) :=
        div_le_div_of_nonneg_right hHupper hnReal.le
      _ = 2 * a / L n := by
        field_simp [hnReal.ne', hL.ne']
  have hBratio :
      B / (n : Real) <= 1 / (2 * L n ^ 2) := by
    calc
      B / (n : Real) <=
          ((n : Real) / (2 * L n ^ 2)) / (n : Real) :=
        div_le_div_of_nonneg_right hBupper hnReal.le
      _ = 1 / (2 * L n ^ 2) := by
        field_simp [hnReal.ne', hL.ne']
  have hinvLog :
      1 / Real.log (yNat n : Real) <= 5 / L n := by
    apply (div_le_div_iff₀ hlog hL).2
    nlinarith [hlogLower]
  have hproduct :
      (H / (n : Real) + B / (n : Real)) *
          (1 / Real.log (yNat n : Real)) <=
        (2 * a / L n + 1 / (2 * L n ^ 2)) *
          (5 / L n) := by
    exact
      mul_le_mul (add_le_add hHratio hBratio) hinvLog
        (one_div_nonneg.mpr hlog.le)
        (add_nonneg (div_nonneg (by positivity) hL.le)
          (div_nonneg (by norm_num)
            (mul_nonneg (by norm_num) (sq_nonneg (L n)))))
  have hLsqPos : 0 < L n ^ 2 := sq_pos_of_pos hL
  have hLsqLeCube : L n ^ 2 <= L n ^ 3 := by
    calc
      L n ^ 2 = L n ^ 2 * 1 := by ring
      _ <= L n ^ 2 * L n :=
        mul_le_mul_of_nonneg_left hLone (sq_nonneg (L n))
      _ = L n ^ 3 := by ring
  have hround :
      5 / (2 * L n ^ 3) <= 5 / (2 * L n ^ 2) := by
    exact
      div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (by norm_num) hLsqPos)
        (mul_le_mul_of_nonneg_left hLsqLeCube (by norm_num))
  calc
    ((H + B) / (n : Real)) *
        (1 / Real.log (yNat n : Real)) =
        (H / (n : Real) + B / (n : Real)) *
          (1 / Real.log (yNat n : Real)) := by ring
    _ <= (2 * a / L n + 1 / (2 * L n ^ 2)) *
          (5 / L n) := hproduct
    _ = 10 * a / L n ^ 2 + 5 / (2 * L n ^ 3) := by ring
    _ <= 10 * a / L n ^ 2 + 5 / (2 * L n ^ 2) :=
      add_le_add le_rfl hround
    _ = (10 * a + 5 / 2) / L n ^ 2 := by ring
    _ <= 15 * (a + 1) / L n ^ 2 := by
      exact
        div_le_div_of_nonneg_right
          (by nlinarith : 10 * a + 5 / 2 <= 15 * (a + 1))
          hLsqPos.le

/-! ## Finite displacement bounds in adapter form -/

theorem
    roughCanonicalFourFiveDeepUpperFrozenDisplacement_le
    {n b : Nat} {c deltaStar : Real}
    (hn : 0 < n) (hc : 0 < c)
    (hLone : 1 <= L n)
    (hlogLower :
      (1 / 5 : Real) * L n <= Real.log (yNat n : Real))
    (htail :
      (upperTailLength c n : Real) <=
        2 * c * (n : Real) / L n)
    (hcutoff :
      (tangentPaperExceptionalCutoff deltaStar n : Real) <=
        (n : Real) / L n ^ 2)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2)) :
    ∀ t ∈ Set.Icc
        (roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b (2 * n) : Real)
        (roughCanonicalExceptionalPhysicalUpperEndpoint
          b (2 * n + upperTailLength c n) : Real),
      abs (Real.log t / Real.log (yNat n : Real) -
          roughCanonicalFourFiveFrozenCoordinate n b) <=
        roughCanonicalFourFiveDeepUpperDisplacementConstant c /
          L n ^ 2 := by
  intro t ht
  have hbData := Finset.mem_Icc.mp hb
  have hbPosNat : 0 < b := by omega
  have hbPos : (0 : Real) < (b : Real) := by
    exact_mod_cast hbPosNat
  have hnReal : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have hL : 0 < L n := zero_lt_one.trans_le hLone
  have hlog : 0 < Real.log (yNat n : Real) :=
    (mul_pos (by norm_num) hL).trans_le hlogLower
  have hbScale :=
    deepCore_cast_le_self_div_two_L_sq hb hcutoff
  have hbHalf :=
    deepCore_cast_le_self_div_two hLone hb hcutoff
  have hsPos :
      0 < 2 * (n : Real) / (b : Real) :=
    div_pos (by positivity) hbPos
  have hsFour :
      4 <= 2 * (n : Real) / (b : Real) := by
    apply (le_div_iff₀ hbPos).2
    nlinarith
  have hqLeLower :
      (2 * n) / b <=
        roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b (2 * n) := by
    unfold roughCanonicalExceptionalPhysicalLowerEndpoint
    exact le_max_left _ _
  have htLowerQuotient :
      (((2 * n) / b : Nat) : Real) <= t := by
    have hcast :
        (((2 * n) / b : Nat) : Real) <=
          (roughCanonicalExceptionalPhysicalLowerEndpoint
            n deltaStar b (2 * n) : Real) := by
      exact_mod_cast hqLeLower
    exact hcast.trans ht.1
  have hqRound :
      2 * (n : Real) / (b : Real) <
        (((2 * n) / b : Nat) : Real) + 1 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (roughRealQuotient_lt_natQuotient_add_one
        (N := 2 * n) hbPosNat)
  have hlowerError :
      2 * (n : Real) / (b : Real) - t < 1 := by
    linarith
  have htUpper :
      t <= ((2 * n + upperTailLength c n : Nat) : Real) /
          (b : Real) := by
    calc
      t <=
          (roughCanonicalExceptionalPhysicalUpperEndpoint
            b (2 * n + upperTailLength c n) : Real) := ht.2
      _ = (((2 * n + upperTailLength c n) / b : Nat) : Real) := rfl
      _ <= ((2 * n + upperTailLength c n : Nat) : Real) /
          (b : Real) := Nat.cast_div_le (α := Real)
  have hupperModel :
      ((2 * n + upperTailLength c n : Nat) : Real) / (b : Real) =
        2 * (n : Real) / (b : Real) +
          (upperTailLength c n : Real) / (b : Real) := by
    push_cast
    ring
  have hupperError :
      t - 2 * (n : Real) / (b : Real) <=
        (upperTailLength c n : Real) / (b : Real) := by
    rw [hupperModel] at htUpper
    linarith
  have hE :
      0 <= (upperTailLength c n : Real) / (b : Real) + 1 := by
    positivity
  have hdistance :
      abs (t - 2 * (n : Real) / (b : Real)) <=
        (upperTailLength c n : Real) / (b : Real) + 1 := by
    rw [abs_le]
    constructor
    · have htailDivNonneg :
          0 <= (upperTailLength c n : Real) / (b : Real) :=
        div_nonneg (Nat.cast_nonneg _) hbPos.le
      have hlower' :
          -(1 : Real) < t - 2 * (n : Real) / (b : Real) := by
        calc
          -(1 : Real) <
              -(2 * (n : Real) / (b : Real) - t) :=
            neg_lt_neg hlowerError
          _ = t - 2 * (n : Real) / (b : Real) := by ring
      linarith
    · linarith [hupperError]
  have hhalf :
      (2 * (n : Real) / (b : Real)) / 2 <= t := by
    nlinarith
  have hraw :=
    abs_normalizedLog_sub_le_of_div_le_and_abs_sub_le
      (y := yNat n) (s := 2 * (n : Real) / (b : Real))
      (t := t) (R := 2)
      (E := (upperTailLength c n : Real) / (b : Real) + 1)
      hlog hsPos (by norm_num) hE hhalf hdistance
  have hrawEq :
      2 * ((upperTailLength c n : Real) / (b : Real) + 1) /
          ((2 * (n : Real) / (b : Real)) *
            Real.log (yNat n : Real)) =
        (((upperTailLength c n : Real) + (b : Real)) / (n : Real)) *
          (1 / Real.log (yNat n : Real)) := by
    field_simp [hbPos.ne', hnReal.ne', hlog.ne']
  have hscale :=
    short_displacement_scale
      (n := n) (H := (upperTailLength c n : Real))
      (B := (b : Real)) (a := c)
      hn hc.le hLone hlogLower (Nat.cast_nonneg _) htail
      (Nat.cast_nonneg _) hbScale
  calc
    abs (Real.log t / Real.log (yNat n : Real) -
        roughCanonicalFourFiveFrozenCoordinate n b) <=
        2 * ((upperTailLength c n : Real) / (b : Real) + 1) /
          ((2 * (n : Real) / (b : Real)) *
            Real.log (yNat n : Real)) := by
      simpa only [roughCanonicalFourFiveFrozenCoordinate] using hraw
    _ = (((upperTailLength c n : Real) + (b : Real)) / (n : Real)) *
          (1 / Real.log (yNat n : Real)) := hrawEq
    _ <= roughCanonicalFourFiveDeepUpperDisplacementConstant c /
          L n ^ 2 := by
      exact hscale



theorem
    roughCanonicalFourFiveDeepBroadFrozenDisplacement_le
    {K0 n b : Nat} {c deltaStar : Real}
    (hn : 0 < n)
    (hLone : 1 <= L n)
    (hlogLower :
      (1 / 5 : Real) * L n <= Real.log (yNat n : Real))
    (hcutoff :
      (tangentPaperExceptionalCutoff deltaStar n : Real) <=
        (n : Real) / L n ^ 2)
    (_hdepth :
      (K0 + 1) * upperTailLength c n <= n / 2)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2)) :
    ∀ t ∈ Set.Icc
        (roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b n : Real)
        (roughCanonicalExceptionalPhysicalUpperEndpoint b
          (2 * n - (K0 + 1) * upperTailLength c n) : Real),
      abs (Real.log t / Real.log (yNat n : Real) -
          roughCanonicalFourFiveFrozenCoordinate n b) <=
        roughCanonicalFourFiveDeepBroadDisplacementConstant / L n := by
  intro t ht
  have hbData := Finset.mem_Icc.mp hb
  have hbPosNat : 0 < b := by omega
  have hbPos : (0 : Real) < (b : Real) := by
    exact_mod_cast hbPosNat
  have hnReal : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have hL : 0 < L n := zero_lt_one.trans_le hLone
  have hlog : 0 < Real.log (yNat n : Real) :=
    (mul_pos (by norm_num) hL).trans_le hlogLower
  have hbHalf :=
    deepCore_cast_le_self_div_two hLone hb hcutoff
  have hsPos :
      0 < 2 * (n : Real) / (b : Real) :=
    div_pos (by positivity) hbPos
  have hsFour :
      4 <= 2 * (n : Real) / (b : Real) := by
    apply (le_div_iff₀ hbPos).2
    nlinarith
  have hqLeLower :
      n / b <=
        roughCanonicalExceptionalPhysicalLowerEndpoint
          n deltaStar b n := by
    unfold roughCanonicalExceptionalPhysicalLowerEndpoint
    exact le_max_left _ _
  have htLowerQuotient :
      ((n / b : Nat) : Real) <= t := by
    have hcast :
        ((n / b : Nat) : Real) <=
          (roughCanonicalExceptionalPhysicalLowerEndpoint
            n deltaStar b n : Real) := by
      exact_mod_cast hqLeLower
    exact hcast.trans ht.1
  have hqRound :
      (n : Real) / (b : Real) <
        ((n / b : Nat) : Real) + 1 :=
    roughRealQuotient_lt_natQuotient_add_one
      (N := n) hbPosNat
  have hlowerError :
      (n : Real) / (b : Real) - t < 1 := by
    linarith
  have hupperNat :
      roughCanonicalExceptionalPhysicalUpperEndpoint b
          (2 * n - (K0 + 1) * upperTailLength c n) <=
        (2 * n) / b := by
    unfold roughCanonicalExceptionalPhysicalUpperEndpoint
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  have htUpperQuotient :
      t <= (((2 * n) / b : Nat) : Real) := by
    have hcast :
        (roughCanonicalExceptionalPhysicalUpperEndpoint b
          (2 * n - (K0 + 1) * upperTailLength c n) : Real) <=
          (((2 * n) / b : Nat) : Real) := by
      exact_mod_cast hupperNat
    exact ht.2.trans hcast
  have htUpper :
      t <= 2 * (n : Real) / (b : Real) := by
    exact htUpperQuotient.trans
      (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_div_le :
            (((2 * n) / b : Nat) : Real) <=
              ((2 * n : Nat) : Real) / (b : Real)))
  have hlowerFrozenError :
      2 * (n : Real) / (b : Real) - t <
        (n : Real) / (b : Real) + 1 := by
    calc
      2 * (n : Real) / (b : Real) - t =
          ((n : Real) / (b : Real) - t) +
            (n : Real) / (b : Real) := by ring
      _ < 1 + (n : Real) / (b : Real) := by
        linarith
      _ = (n : Real) / (b : Real) + 1 := by ring
  have hE :
      0 <= (n : Real) / (b : Real) + 1 := by
    positivity
  have hdistance :
      abs (t - 2 * (n : Real) / (b : Real)) <=
        (n : Real) / (b : Real) + 1 := by
    rw [abs_le]
    constructor
    · have hlower' :
          -((n : Real) / (b : Real) + 1) <
            t - 2 * (n : Real) / (b : Real) := by
        calc
          -((n : Real) / (b : Real) + 1) <
              -(2 * (n : Real) / (b : Real) - t) :=
            neg_lt_neg hlowerFrozenError
          _ = t - 2 * (n : Real) / (b : Real) := by ring
      exact hlower'.le
    · exact (sub_nonpos.mpr htUpper).trans hE
  have hquarter :
      (2 * (n : Real) / (b : Real)) / 4 <= t := by
    nlinarith
  have hraw :=
    abs_normalizedLog_sub_le_of_div_le_and_abs_sub_le
      (y := yNat n) (s := 2 * (n : Real) / (b : Real))
      (t := t) (R := 4)
      (E := (n : Real) / (b : Real) + 1)
      hlog hsPos (by norm_num) hE hquarter hdistance
  have hrawEq :
      4 * ((n : Real) / (b : Real) + 1) /
          ((2 * (n : Real) / (b : Real)) *
            Real.log (yNat n : Real)) =
        (2 * ((n : Real) + (b : Real)) / (n : Real)) *
          (1 / Real.log (yNat n : Real)) := by
    field_simp [hbPos.ne', hnReal.ne', hlog.ne']; ring
  have hfirst :
      2 * ((n : Real) + (b : Real)) / (n : Real) <= 3 := by
    apply (div_le_iff₀ hnReal).2
    nlinarith
  have hinvLog :
      1 / Real.log (yNat n : Real) <= 5 / L n := by
    apply (div_le_div_iff₀ hlog hL).2
    nlinarith [hlogLower]
  have hscale :
      (2 * ((n : Real) + (b : Real)) / (n : Real)) *
          (1 / Real.log (yNat n : Real)) <=
        15 / L n := by
    calc
      (2 * ((n : Real) + (b : Real)) / (n : Real)) *
          (1 / Real.log (yNat n : Real)) <=
          3 * (5 / L n) :=
        mul_le_mul hfirst hinvLog
          (one_div_nonneg.mpr hlog.le) (by norm_num)
      _ = 15 / L n := by ring
  calc
    abs (Real.log t / Real.log (yNat n : Real) -
        roughCanonicalFourFiveFrozenCoordinate n b) <=
        4 * ((n : Real) / (b : Real) + 1) /
          ((2 * (n : Real) / (b : Real)) *
            Real.log (yNat n : Real)) := by
      simpa only [roughCanonicalFourFiveFrozenCoordinate] using hraw
    _ = (2 * ((n : Real) + (b : Real)) / (n : Real)) *
          (1 / Real.log (yNat n : Real)) := hrawEq
    _ <= roughCanonicalFourFiveDeepBroadDisplacementConstant / L n := by
      exact hscale

/-! ## Simultaneous adapter-facing packaging -/



theorem
    roughCanonicalFourFiveDeepFrozenDisplacementBoundsAt_of_scale
    {K0 n b : Nat} {c deltaStar : Real}
    (hn : 0 < n) (hc : 0 < c)
    (hLone : 1 <= L n)
    (hlogLower :
      (1 / 5 : Real) * L n <= Real.log (yNat n : Real))
    (htail :
      (upperTailLength c n : Real) <=
        2 * c * (n : Real) / L n)
    (hcutoff :
      (tangentPaperExceptionalCutoff deltaStar n : Real) <=
        (n : Real) / L n ^ 2)
    (hdepth :
      (K0 + 1) * upperTailLength c n <= n / 2)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2)) :
    RoughCanonicalFourFiveDeepFrozenDisplacementBoundsAt
      K0 n b c deltaStar := by
  have hL : 0 < L n := zero_lt_one.trans_le hLone
  exact
    { upper_D_nonneg :=
        div_nonneg
          (roughCanonicalFourFiveDeepUpperDisplacementConstant_nonneg hc.le)
          (sq_nonneg (L n))
      upper_displacement :=
        roughCanonicalFourFiveDeepUpperFrozenDisplacement_le
          hn hc hLone hlogLower htail hcutoff hb
      high_D_nonneg :=
        div_nonneg
          (roughCanonicalFourFiveDeepHighDisplacementConstant_nonneg
            K0 hc.le)
          (sq_nonneg (L n))
      high_displacement :=
        roughCanonicalFourFiveDeepHighFrozenDisplacement_le
          hn hc hLone hlogLower htail hcutoff hdepth hb
      broad_D_nonneg :=
        div_nonneg
          roughCanonicalFourFiveDeepBroadDisplacementConstant_pos.le hL.le
      broad_displacement :=
        roughCanonicalFourFiveDeepBroadFrozenDisplacement_le
          hn hLone hlogLower hcutoff hdepth hb }







/-! ## Eventual simultaneous form -/

theorem eventually_deepFrozenDisplacement_depth_le_half
    (K0 : Nat) {c : Real} (hc : 0 < c) :
    ∀ᶠ n : Nat in atTop,
      (K0 + 1) * upperTailLength c n <= n / 2 := by
  have hKpos : (0 : Real) < ((K0 + 1 : Nat) : Real) := by positivity
  have hthreshold :
      0 < 1 / (2 * ((K0 + 1 : Nat) : Real)) := by positivity
  have hsmall :=
    (upperTailLength_ratio_tendsto_zero hc).eventually
      (eventually_lt_nhds hthreshold)
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hratio hn
  have hnReal : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have htail :
      (upperTailLength c n : Real) <
        (n : Real) / (2 * ((K0 + 1 : Nat) : Real)) := by
    have hcross := (div_lt_iff₀ hnReal).mp hratio
    calc
      (upperTailLength c n : Real) <
          (1 / (2 * ((K0 + 1 : Nat) : Real))) * (n : Real) :=
        hcross
      _ = (n : Real) / (2 * ((K0 + 1 : Nat) : Real)) := by ring
  have hcross :
      2 * ((K0 + 1 : Nat) : Real) *
          (upperTailLength c n : Real) < (n : Real) := by
    have := (lt_div_iff₀ (mul_pos (by norm_num) hKpos)).mp htail
    nlinarith
  have hnat :
      (2 * (K0 + 1)) * upperTailLength c n < n := by
    exact_mod_cast hcross
  have hnat' :
      2 * ((K0 + 1) * upperTailLength c n) < n := by
    simpa only [mul_assoc] using hnat
  omega

theorem
    eventually_roughCanonicalFourFiveDeepFrozenDisplacementBoundsAt
    (K0 : Nat) {c deltaStar : Real}
    (hc : 0 < c) (hdeltaUpper : deltaStar < 1 / 18) :
    ∀ᶠ n : Nat in atTop, ∀ b : Nat,
      b ∈ roughCanonicalExceptionalDeepCoreSet deltaStar n ->
        RoughCanonicalFourFiveDeepFrozenDisplacementBoundsAt
          K0 n b c deltaStar := by
  have hLTop : Tendsto L atTop atTop := by
    simpa only [L] using
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdeltaOne : deltaStar < 1 :=
    hdeltaUpper.trans (by norm_num)
  filter_upwards [
      eventually_gt_atTop (0 : Nat),
      hLTop.eventually (eventually_ge_atTop (1 : Real)),
      Erdos390.Full.FriableAsymptotic.eventually_one_fifth_L_le_log_yNat,
      eventually_upperTailLength_cast_le_two_mul_secondOrderScale hc,
      eventually_tangentPaperExceptionalCutoff_le_self_div_L_sq hdeltaOne,
      eventually_deepFrozenDisplacement_depth_le_half K0 hc]
      with n hn hLone hlogLower htailScale hcutoff hdepth
  intro b hb
  have hbDeep :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2) := by
    simpa only [roughCanonicalExceptionalDeepCoreSet] using hb
  have htail :
      (upperTailLength c n : Real) <=
        2 * c * (n : Real) / L n := by
    calc
      (upperTailLength c n : Real) <=
          2 * c * secondOrderScale n := htailScale
      _ = 2 * c * (n : Real) / L n := by
        unfold secondOrderScale L
        ring
  exact
    roughCanonicalFourFiveDeepFrozenDisplacementBoundsAt_of_scale
      hn hc hLone hlogLower htail hcutoff hdepth hbDeep

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveDeepEndpointErrorConnector -/
section


/-!
# Endpoint-length errors on the deep exceptional core

The three physical intervals use natural quotient endpoints.  Their lower
endpoints are additionally clipped by the literal real exceptional floor.
This file separates the two effects at a deep smooth core.

* The upper and high lower endpoints are eventually not moved by clipping.
  Their literal lengths therefore differ from the ideal quotient lengths by
  at most one.
* The broad lower endpoint remains clipped.  Its clipping excess is bounded
  directly, and its complete endpoint-length error is
  `O(Z / L + 1)`, where
  `Z = roughCanonicalExceptionalPhysicalRateScale n b`.

The broad statement deliberately retains the `max` in the literal endpoint.
No eventual broad no-clipping assertion is made.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## A generic clipping triangle -/

/-- Replacing the lower endpoint `q` of a natural interval by `max q r`
changes its length by at most the clipping excess `max q r - q`.

This form remains valid when clipping moves the lower endpoint past the
upper endpoint, because natural subtraction then makes the clipped length
zero. -/
theorem abs_clippedNatIntervalLength_sub_ideal_le
    {q r u : Nat} {ideal endpointError : Real}
    (hqu : q <= u)
    (hquotient :
      abs ((((u - q : Nat) : Real)) - ideal) <= endpointError) :
    abs ((((u - max q r : Nat) : Real)) - ideal) <=
      endpointError + ((max q r - q : Nat) : Real) := by
  have hqmax : q <= max q r := le_max_left q r
  have hclip :
      abs ((((u - max q r : Nat) : Real)) -
          ((u - q : Nat) : Real)) <=
        ((max q r - q : Nat) : Real) := by
    by_cases hmaxu : max q r <= u
    · rw [Nat.cast_sub hmaxu, Nat.cast_sub hqmax, Nat.cast_sub hqu]
      have hnonpos :
          (q : Real) - ((max q r : Nat) : Real) <= 0 := by
        exact sub_nonpos.mpr (by exact_mod_cast hqmax)
      rw [show
          (u : Real) - ((max q r : Nat) : Real) -
              ((u : Real) - (q : Real)) =
            (q : Real) - ((max q r : Nat) : Real) by ring,
        abs_of_nonpos hnonpos, neg_sub]
    · have huMax : u <= max q r := by omega
      have hsub :
          u - q <= max q r - q :=
        Nat.sub_le_sub_right huMax q
      rw [Nat.sub_eq_zero_of_le huMax, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (u - q))]
      exact_mod_cast hsub
  calc
    abs ((((u - max q r : Nat) : Real)) - ideal) =
        abs (((((u - max q r : Nat) : Real)) -
            ((u - q : Nat) : Real)) +
          ((((u - q : Nat) : Real)) - ideal)) := by ring
    _ <=
        abs ((((u - max q r : Nat) : Real)) -
            ((u - q : Nat) : Real)) +
          abs ((((u - q : Nat) : Real)) - ideal) :=
      abs_add_le _ _
    _ <= ((max q r - q : Nat) : Real) + endpointError :=
      add_le_add hclip hquotient
    _ = endpointError + ((max q r - q : Nat) : Real) := by ring

/-! ## Deep upper/high no-clipping -/





/-- The deep upper physical interval has the literal quotient-length error
`<= 1` whenever its lower endpoint is not clipped. -/
theorem roughCanonicalFourFiveDeepUpperEndpointLengthError_le_one
    {n b : Nat} {c deltaStar : Real}
    (hb : 0 < b)
    (hclip :
      roughCanonicalRealExceptionalRoughCutoff n deltaStar <=
        (2 * n) / b) :
    abs (((roughCanonicalExceptionalPhysicalUpperEndpoint b
            (2 * n + upperTailLength c n) -
          roughCanonicalExceptionalPhysicalLowerEndpoint
            n deltaStar b (2 * n) : Nat) : Real) -
        (upperTailLength c n : Real) / (b : Real)) <= 1 := by
  simpa only [show
      2 * n + upperTailLength c n - 2 * n =
        upperTailLength c n by omega] using
    (abs_roughCanonicalExceptionalPhysicalEndpoint_length_sub_ideal_le_one
      (n := n) (b := b) (lo := 2 * n)
      (hi := 2 * n + upperTailLength c n)
      (deltaStar := deltaStar) hb (by omega) hclip)

/-- The deep high physical interval has the literal quotient-length error
`<= 1` whenever its lower endpoint is not clipped. -/
theorem roughCanonicalFourFiveDeepHighEndpointLengthError_le_one
    {K0 n b : Nat} {c deltaStar : Real}
    (hb : 0 < b)
    (hdepth :
      (K0 + 1) * upperTailLength c n <= n)
    (hclip :
      roughCanonicalRealExceptionalRoughCutoff n deltaStar <=
        (2 * n - (K0 + 1) * upperTailLength c n) / b) :
    abs (((roughCanonicalExceptionalPhysicalUpperEndpoint b (2 * n) -
          roughCanonicalExceptionalPhysicalLowerEndpoint n deltaStar b
            (2 * n - (K0 + 1) * upperTailLength c n) : Nat) : Real) -
        (((K0 + 1) * upperTailLength c n : Nat) : Real) /
          (b : Real)) <= 1 := by
  have hdepthTwo :
      (K0 + 1) * upperTailLength c n <= 2 * n := by omega
  have hlength :
      2 * n - (2 * n - (K0 + 1) * upperTailLength c n) =
        (K0 + 1) * upperTailLength c n := by
    omega
  simpa only [hlength] using
    (abs_roughCanonicalExceptionalPhysicalEndpoint_length_sub_ideal_le_one
      (n := n) (b := b)
      (lo := 2 * n - (K0 + 1) * upperTailLength c n)
      (hi := 2 * n) (deltaStar := deltaStar)
      hb (by omega) hclip)

/-! ## The clipped broad endpoint -/



/-- The complete clipped broad endpoint-length error is
`O(Z/L+1)`.  In particular, the statement does not replace its lower
endpoint by `n/b`. -/
theorem roughCanonicalFourFiveDeepBroadEndpointLengthError_le
    {K0 n b : Nat} {c deltaStar : Real}
    (hn : 0 < n)
    (hLone : 1 <= L n)
    (hLpower : L n <= (n : Real) ^ deltaStar)
    (hdepth :
      (K0 + 1) * upperTailLength c n <= n)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2)) :
    abs (((roughCanonicalExceptionalPhysicalUpperEndpoint b
            (2 * n - (K0 + 1) * upperTailLength c n) -
          roughCanonicalExceptionalPhysicalLowerEndpoint
            n deltaStar b n : Nat) : Real) -
        ((n - (K0 + 1) * upperTailLength c n : Nat) : Real) /
          (b : Real)) <=
      2 *
        (roughCanonicalExceptionalPhysicalRateScale n b / L n + 1) := by
  have hbData := Finset.mem_Icc.mp hb
  have hbPos : 0 < b := by omega
  have hhighLower :
      n <= 2 * n - (K0 + 1) * upperTailLength c n := by
    omega
  have hquotient :=
    abs_natQuotientIntervalLength_sub_realLength_le_one
      (lo := n)
      (hi := 2 * n - (K0 + 1) * upperTailLength c n)
      (b := b) hbPos hhighLower
  have hphysicalLength :
      (2 * n - (K0 + 1) * upperTailLength c n) - n =
        n - (K0 + 1) * upperTailLength c n := by
    omega
  have hquotient' :
      abs (((((2 * n - (K0 + 1) * upperTailLength c n) / b -
            n / b : Nat) : Real)) -
          ((n - (K0 + 1) * upperTailLength c n : Nat) : Real) /
            (b : Real)) <= 1 := by
    simpa only [hphysicalLength] using hquotient
  have htriangle :=
    abs_clippedNatIntervalLength_sub_ideal_le
      (q := n / b)
      (r := roughCanonicalRealExceptionalRoughCutoff n deltaStar)
      (u := (2 * n - (K0 + 1) * upperTailLength c n) / b)
      (ideal :=
        ((n - (K0 + 1) * upperTailLength c n : Nat) : Real) /
          (b : Real))
      (endpointError := 1)
      (Nat.div_le_div_right hhighLower) hquotient'
  have hexcess :=
    roughCanonicalFourFiveDeepBroadClippingExcess_le
      hn hLone hLpower hb
  have hrateNonneg :
      0 <= roughCanonicalExceptionalPhysicalRateScale n b / L n := by
    exact
      div_nonneg
        (by
          unfold roughCanonicalExceptionalPhysicalRateScale
          exact_mod_cast
            (Nat.zero_le (3 * n / b + 1)))
        (zero_lt_one.trans_le hLone).le
  calc
    abs (((roughCanonicalExceptionalPhysicalUpperEndpoint b
            (2 * n - (K0 + 1) * upperTailLength c n) -
          roughCanonicalExceptionalPhysicalLowerEndpoint
            n deltaStar b n : Nat) : Real) -
        ((n - (K0 + 1) * upperTailLength c n : Nat) : Real) /
          (b : Real)) <=
      1 +
        ((max (n / b)
              (roughCanonicalRealExceptionalRoughCutoff n deltaStar) -
            n / b : Nat) : Real) := by
      simpa only [roughCanonicalExceptionalPhysicalUpperEndpoint,
        roughCanonicalExceptionalPhysicalLowerEndpoint] using htriangle
    _ <=
        1 +
          (roughCanonicalExceptionalPhysicalRateScale n b / L n + 1) :=
      by linarith
    _ <=
        2 *
          (roughCanonicalExceptionalPhysicalRateScale n b / L n + 1) := by
      nlinarith

/-! ## Adapter-facing package -/



/-- Finite construction of all three endpoint-length inputs from the scale
comparisons used on the deep core. -/
theorem roughCanonicalFourFiveDeepEndpointLengthErrorsAt_of_scale
    {K0 n b : Nat} {c deltaStar : Real}
    (hn : 0 < n)
    (hLone : 1 <= L n)
    (hLpower : L n <= (n : Real) ^ deltaStar)
    (hpowerTwo : 2 <= (n : Real) ^ deltaStar)
    (hdepth :
      (K0 + 1) * upperTailLength c n <= n / 2)
    (hb :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2)) :
    RoughCanonicalFourFiveDeepEndpointLengthErrorsAt
      K0 n b c deltaStar := by
  have hbPos : 0 < b := by
    have := (Finset.mem_Icc.mp hb).1
    omega
  obtain ⟨hupperClip, hhighClip⟩ :=
    roughCanonicalFourFiveDeepUpperHigh_noClipping_of_scale
      hn hpowerTwo hdepth hb
  exact
    { upper_noClipping := hupperClip
      high_noClipping := hhighClip
      upper_length_error :=
        roughCanonicalFourFiveDeepUpperEndpointLengthError_le_one
          hbPos hupperClip
      high_length_error :=
        roughCanonicalFourFiveDeepHighEndpointLengthError_le_one
          hbPos (by omega) hhighClip
      broad_length_error :=
        roughCanonicalFourFiveDeepBroadEndpointLengthError_le
          hn hLone hLpower (by omega) hb }







/-! ## Eventual deep-core form -/

/-- A fixed positive exceptional exponent eventually dominates the one
logarithm needed by the broad clipping estimate. -/
theorem eventually_deepEndpointError_L_le_rpow
    {deltaStar : Real} (hdelta : 0 < deltaStar) :
    ∀ᶠ n : Nat in atTop,
      L n <= (n : Real) ^ deltaStar := by
  have hreal :
      Tendsto
        (fun x : Real =>
          Real.log x ^ (1 : Real) / x ^ deltaStar)
        atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop
      (1 : Real) hdelta).tendsto_div_nhds_zero
  have hratio :
      Tendsto
        (fun n : Nat => L n / (n : Real) ^ deltaStar)
        atTop (nhds 0) := by
    have hnat := hreal.comp tendsto_natCast_atTop_atTop
    apply hnat.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp only [Function.comp_apply, L, Real.rpow_one]
  have hratioOne :=
    hratio.eventually
      (eventually_le_nhds (by norm_num : (0 : Real) < 1))
  filter_upwards [hratioOne, eventually_gt_atTop 0] with n hratioOne hn
  have hnReal : (0 : Real) < (n : Real) := by
    exact_mod_cast hn
  have hpowerPos : 0 < (n : Real) ^ deltaStar :=
    Real.rpow_pos_of_pos hnReal deltaStar
  exact (div_le_one hpowerPos).mp hratioOne



/-- All three deep endpoint-length inputs hold simultaneously eventually.
The broad conclusion remains the clipped `O(Z/L+1)` statement. -/
theorem eventually_roughCanonicalFourFiveDeepEndpointLengthErrorsAt
    (K0 : Nat) {c deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar) :
    ∀ᶠ n : Nat in atTop, ∀ b : Nat,
      b ∈ roughCanonicalExceptionalDeepCoreSet deltaStar n ->
        RoughCanonicalFourFiveDeepEndpointLengthErrorsAt
          K0 n b c deltaStar := by
  have hLTop : Tendsto L atTop atTop := by
    simpa only [L] using
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [
      eventually_gt_atTop (0 : Nat),
      hLTop.eventually (eventually_ge_atTop (2 : Real)),
      eventually_deepEndpointError_L_le_rpow hdelta,
      eventually_deepFrozenDisplacement_depth_le_half K0 hc]
      with n hn hLtwo hLpower hdepth
  intro b hb
  have hbDeep :
      b ∈ Finset.Icc 1
        (tangentPaperExceptionalCutoff deltaStar n / 2) := by
    simpa only [roughCanonicalExceptionalDeepCoreSet] using hb
  exact
    roughCanonicalFourFiveDeepEndpointLengthErrorsAt_of_scale
      hn (by linarith) hLpower (hLtwo.trans hLpower) hdepth hbDeep

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveDeepIntervalEstimateConnector -/
section


/-!
# Deep exceptional four/five interval estimates

This connector assembles the three inputs already isolated for a deep
smooth core:

* the uniform arithmetic `Z / L^3` estimate;
* freezing at the literal coordinate, using the uniform compact `C¹`
  kernel bound and the deep displacement package;
* the literal endpoint-length errors.

The upper and high intervals use their eventual no-clipping conclusions.
The broad interval continues to use its clipped lower endpoint.  If that
clipping passes the broad upper endpoint, the literal interval is empty and
the same endpoint budget controls the removed frozen main term.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Algebraic rate absorption -/





/-! ## Generic one-interval assemblers -/





theorem roughCanonicalFourFiveDeepShortEstimateConstant_nonneg
    {P C D a : Real}
    (hP : 0 <= P) (hC : 0 <= C) (hD : 0 <= D) (ha : 0 <= a) :
    0 <= roughCanonicalFourFiveDeepShortEstimateConstant P C D a := by
  unfold roughCanonicalFourFiveDeepShortEstimateConstant
  positivity

theorem roughCanonicalFourFiveDeepBroadEstimateConstant_nonneg
    {P C D : Real}
    (hP : 0 <= P) (hC : 0 <= C) (hD : 0 <= D) :
    0 <= roughCanonicalFourFiveDeepBroadEstimateConstant P C D := by
  unfold roughCanonicalFourFiveDeepBroadEstimateConstant
  positivity













/-! ## The three fixed deep constants -/







theorem roughCanonicalFourFiveDeepUpperEstimateConstant_nonneg
    {P C c : Real}
    (hP : 0 <= P) (hC : 0 <= C) (hc : 0 <= c) :
    0 <= roughCanonicalFourFiveDeepUpperEstimateConstant P C c := by
  unfold roughCanonicalFourFiveDeepUpperEstimateConstant
  exact
    roughCanonicalFourFiveDeepShortEstimateConstant_nonneg
      hP hC
      (roughCanonicalFourFiveDeepUpperDisplacementConstant_nonneg hc) hc

theorem roughCanonicalFourFiveDeepHighEstimateConstant_nonneg
    (K0 : Nat) {P C c : Real}
    (hP : 0 <= P) (hC : 0 <= C) (hc : 0 <= c) :
    0 <= roughCanonicalFourFiveDeepHighEstimateConstant K0 P C c := by
  unfold roughCanonicalFourFiveDeepHighEstimateConstant
  exact
    roughCanonicalFourFiveDeepShortEstimateConstant_nonneg
      hP hC
      (roughCanonicalFourFiveDeepHighDisplacementConstant_nonneg K0 hc)
      (mul_nonneg (Nat.cast_nonneg _) hc)

theorem roughCanonicalFourFiveDeepBroadFinalEstimateConstant_nonneg
    {P C : Real} (hP : 0 <= P) (hC : 0 <= C) :
    0 <= roughCanonicalFourFiveDeepBroadFinalEstimateConstant P C := by
  unfold roughCanonicalFourFiveDeepBroadFinalEstimateConstant
  exact
    roughCanonicalFourFiveDeepBroadEstimateConstant_nonneg
      hP hC roughCanonicalFourFiveDeepBroadDisplacementConstant_pos.le

/-! ## Finite three-interval assembly -/



/-! ## Eventual three-interval package -/

/-- Uniform eventual upper, high, and clipped-broad estimates on every
deep smooth core.  The three constants are fixed before `n` and are
explicitly nonnegative. -/
theorem
    exists_eventually_roughCanonicalSignedExceptionalDeepIntervalEstimates
    (K0 : Nat) {c deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∃ Cplus Chigh Cbroad : Real,
      0 <= Cplus ∧ 0 <= Chigh ∧ 0 <= Cbroad ∧
      ∀ᶠ n : Nat in atTop, ∀ b : Nat,
        b ∈ roughCanonicalExceptionalDeepCoreSet deltaStar n ->
          RoughCanonicalSignedExceptionalDeepIntervalEstimate
            K0 n b c deltaStar Cplus Chigh Cbroad := by
  obtain ⟨Carithmetic, hCarithmetic, harithmeticEventually⟩ :=
    exists_eventually_roughCanonicalExceptionalPhysicalInterval_paperRate
      (deltaStar := deltaStar)
  obtain ⟨Ckernel, hCkernel, hbound⟩ :=
    exists_fourFiveContinuumMixtureKernel_uniform_C1_bound
  let P :=
    roughCanonicalFourFiveIntervalPaperRateConstant Carithmetic
  have hP : 0 <= P := by
    dsimp only [P]
    exact
      roughCanonicalFourFiveIntervalPaperRateConstant_nonneg
        hCarithmetic.le
  let Cplus :=
    roughCanonicalFourFiveDeepUpperEstimateConstant P Ckernel c
  let Chigh :=
    roughCanonicalFourFiveDeepHighEstimateConstant
      K0 P Ckernel c
  let Cbroad :=
    roughCanonicalFourFiveDeepBroadFinalEstimateConstant P Ckernel
  refine ⟨Cplus, Chigh, Cbroad, ?_, ?_, ?_, ?_⟩
  · dsimp only [Cplus]
    exact
      roughCanonicalFourFiveDeepUpperEstimateConstant_nonneg
        hP hCkernel.le hc.le
  · dsimp only [Chigh]
    exact
      roughCanonicalFourFiveDeepHighEstimateConstant_nonneg
        K0 hP hCkernel.le hc.le
  · dsimp only [Cbroad]
    exact
      roughCanonicalFourFiveDeepBroadFinalEstimateConstant_nonneg
        hP hCkernel.le
  · have hLTop : Tendsto L atTop atTop := by
      simpa only [L] using
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [
        harithmeticEventually,
        eventually_roughCanonicalExceptionalCommonEndpointGeometry
          hdelta.le hdeltaUpper,
        eventually_roughCanonicalFourFiveFrozenCoordinate_mem_padded_of_deepCore
          hdelta.le hdeltaUpper,
        eventually_roughCanonicalFourFiveDeepFrozenDisplacementBoundsAt
          K0 hc hdeltaUpper,
        eventually_roughCanonicalFourFiveDeepEndpointLengthErrorsAt
          K0 hc hdelta,
        roughCanonicalExceptional_yNat_tendsto_atTop.eventually
          (eventually_ge_atTop (2 : Nat)),
        hLTop.eventually (eventually_ge_atTop (1 : Real)),
        Erdos390.Full.FriableAsymptotic.eventually_one_fifth_L_le_log_yNat,
        eventually_upperTailLength_cast_le_two_mul_secondOrderScale hc,
        eventually_upperTailLength_le hc]
        with n harithmeticN hcommonN hcoordinateN hdisplacementN
          hendpointN hy hLone hlogLower htailScale htailNat
    intro b hb
    have hbDeep :
        b ∈ Finset.Icc 1
          (tangentPaperExceptionalCutoff deltaStar n / 2) := by
      simpa only [roughCanonicalExceptionalDeepCoreSet] using hb
    have htail :
        (upperTailLength c n : Real) <=
          2 * c * (n : Real) / L n := by
      calc
        (upperTailLength c n : Real) <=
            2 * c * secondOrderScale n := htailScale
        _ = 2 * c * (n : Real) / L n := by
          unfold secondOrderScale L
          ring
    exact
      roughCanonicalSignedExceptionalDeepIntervalEstimate_of_inputs
        hy hc.le hP hCkernel.le hLone hlogLower htail htailNat
        hcommonN (hcoordinateN b hbDeep) hb hbound
        (harithmeticN b)
        (hdisplacementN b hb) (hendpointN b hb)

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveCutoffIntervalPrecursorConnector -/
section


/-!
# Positive cutoff-interval precursor for the signed four/five chamber

The cutoff band does not need a frozen main term.  On every nonempty
geometry-certified interval we freeze at the fixed padded endpoint `4.1`,
choose ideal length zero, and charge the literal interval span as endpoint
error.  The choices

`u0 = 41/10`, `D = 3/5`, `idealLength = 0`

therefore turn the existing freezing adapter into a positive cardinality
bound.  Empty intervals contribute zero.

This file also proves the generic clipped-span estimate and scales the upper
and high spans to `Z/L^2`, and the broad span to `Z/L`.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Generic clipped spans -/





/-! ## Freezing at the fixed padded endpoint -/



/-! ## Span scaling -/









/-! ## Three cutoff constants -/







theorem roughCanonicalFourFiveCutoffUpperEstimateConstant_nonneg
    {P Ckernel c : Real}
    (hP : 0 <= P) (hCkernel : 0 <= Ckernel) (hc : 0 <= c) :
    0 <= roughCanonicalFourFiveCutoffUpperEstimateConstant P Ckernel c := by
  unfold roughCanonicalFourFiveCutoffUpperEstimateConstant
  positivity

theorem roughCanonicalFourFiveCutoffHighEstimateConstant_nonneg
    (K0 : Nat) {P Ckernel c : Real}
    (hP : 0 <= P) (hCkernel : 0 <= Ckernel) (hc : 0 <= c) :
    0 <=
      roughCanonicalFourFiveCutoffHighEstimateConstant K0 P Ckernel c := by
  unfold roughCanonicalFourFiveCutoffHighEstimateConstant
  positivity

theorem roughCanonicalFourFiveCutoffBroadEstimateConstant_nonneg
    {P Ckernel : Real}
    (hP : 0 <= P) (hCkernel : 0 <= Ckernel) :
    0 <= roughCanonicalFourFiveCutoffBroadEstimateConstant P Ckernel := by
  unfold roughCanonicalFourFiveCutoffBroadEstimateConstant
  positivity

/-! ## Finite geometry-or-empty cutoff assembly -/



/-! ## Eventual cutoff estimates -/

theorem
    exists_eventually_roughCanonicalSignedExceptionalCutoffIntervalEstimates
    (K0 : Nat) {c deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 <= deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∃ Cplus Chigh Cbroad : Real,
      0 <= Cplus ∧ 0 <= Chigh ∧ 0 <= Cbroad ∧
      ∀ᶠ n : Nat in atTop, ∀ b : Nat,
        b ∈ roughCanonicalExceptionalCutoffCoreSet deltaStar n ->
          RoughCanonicalSignedExceptionalCutoffIntervalEstimate
            K0 n b c deltaStar Cplus Chigh Cbroad := by
  obtain ⟨Carithmetic, hCarithmetic, harithmeticEventually⟩ :=
    exists_eventually_roughCanonicalExceptionalPhysicalInterval_paperRate
      (deltaStar := deltaStar)
  obtain ⟨Ckernel, hCkernel, hbound⟩ :=
    exists_fourFiveContinuumMixtureKernel_uniform_C1_bound
  let P :=
    roughCanonicalFourFiveIntervalPaperRateConstant Carithmetic
  have hP : 0 <= P := by
    dsimp only [P]
    exact
      roughCanonicalFourFiveIntervalPaperRateConstant_nonneg
        hCarithmetic.le
  let Cplus :=
    roughCanonicalFourFiveCutoffUpperEstimateConstant P Ckernel c
  let Chigh :=
    roughCanonicalFourFiveCutoffHighEstimateConstant K0 P Ckernel c
  let Cbroad :=
    roughCanonicalFourFiveCutoffBroadEstimateConstant P Ckernel
  refine ⟨Cplus, Chigh, Cbroad, ?_, ?_, ?_, ?_⟩
  · dsimp only [Cplus]
    exact
      roughCanonicalFourFiveCutoffUpperEstimateConstant_nonneg
        hP hCkernel.le hc.le
  · dsimp only [Chigh]
    exact
      roughCanonicalFourFiveCutoffHighEstimateConstant_nonneg
        K0 hP hCkernel.le hc.le
  · dsimp only [Cbroad]
    exact
      roughCanonicalFourFiveCutoffBroadEstimateConstant_nonneg
        hP hCkernel.le
  · have hLTop : Tendsto L atTop atTop := by
      simpa only [L] using
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [
        harithmeticEventually,
        eventually_roughCanonicalExceptional_threePhysicalIntervals_geometry_or_empty
          (K0 := K0) hc hdelta hdeltaUpper,
        roughCanonicalExceptional_yNat_tendsto_atTop.eventually
          (eventually_ge_atTop (2 : Nat)),
        hLTop.eventually (eventually_ge_atTop (1 : Real)),
        Erdos390.Full.FriableAsymptotic.eventually_one_fifth_L_le_log_yNat,
        eventually_upperTailLength_cast_le_two_mul_secondOrderScale hc]
        with n harithmeticN hgeometryN hy hLone hlogLower htailScale
    intro b hb
    have hbData := Finset.mem_Ioc.mp
      (by simpa only [roughCanonicalExceptionalCutoffCoreSet] using hb)
    have hbPrefix :
        b ∈ Finset.Icc 1
          (2 * tangentPaperExceptionalCutoff deltaStar n) := by
      exact Finset.mem_Icc.mpr ⟨by omega, hbData.2⟩
    have htail :
        (upperTailLength c n : Real) <=
          2 * c * (n : Real) / L n := by
      calc
        (upperTailLength c n : Real) <=
            2 * c * secondOrderScale n := htailScale
        _ = 2 * c * (n : Real) / L n := by
          unfold secondOrderScale L
          ring
    have hestimate :=
      roughCanonicalSignedExceptionalCutoffIntervalEstimate_of_geometry_or_empty
        (K0 := K0) (n := n) (b := b)
        (c := c) (deltaStar := deltaStar)
        (P := P) (Ckernel := Ckernel)
        hy hc.le hP hCkernel.le hLone hlogLower htail hb
        hbound
        (fun A B hgeometry => by
          dsimp only [P]
          exact harithmeticN b A B hgeometry)
        (hgeometryN b hbPrefix)
    simpa only [Cplus, Chigh, Cbroad] using hestimate

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveRemainingInputsConnector -/
section


/-!
# Remaining inputs for the signed exceptional four/five chamber

This connector combines the three independent precursor layers:

* the routine scalar and padded-coordinate geometry;
* the three frozen deep-prefix interval estimates;
* the three positive cutoff-band interval estimates.

The result is the exact six-constant
`RoughCanonicalSignedExceptionalFourFiveRemainingInputs` package consumed
by the existing chamber connector.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Finite assembly -/

/-- At one value of `n`, the geometry precursor and the two three-interval
packages give the exact chamber input record. -/
theorem
    roughCanonicalSignedExceptionalFourFiveChamberInputAt_of_precursors
    {W K0 n : Nat} {c deltaStar : Real}
    {deepPlus deepHigh deepBroad
      cutoffPlus cutoffHigh cutoffBroad : Real}
    (hgeometry :
      RoughCanonicalSignedExceptionalFourFiveGeometryPrecursorAt
        W n deltaStar)
    (hdeep :
      ∀ b ∈ roughCanonicalExceptionalDeepCoreSet deltaStar n,
        RoughCanonicalSignedExceptionalDeepIntervalEstimate
          K0 n b c deltaStar deepPlus deepHigh deepBroad)
    (hcutoff :
      ∀ b ∈ roughCanonicalExceptionalCutoffCoreSet deltaStar n,
        RoughCanonicalSignedExceptionalCutoffIntervalEstimate
          K0 n b c deltaStar cutoffPlus cutoffHigh cutoffBroad) :
    RoughCanonicalSignedExceptionalFourFiveChamberInputAt
      W K0 n c deltaStar
      deepPlus deepHigh deepBroad
      cutoffPlus cutoffHigh cutoffBroad := by
  exact
    { n_two := hgeometry.scalar_bounds.n_two
      head_le_yNat := hgeometry.scalar_bounds.head_le_yNat
      core_cutoff_le_yNat :=
        hgeometry.scalar_bounds.core_cutoff_le_yNat
      log_scale_one := hgeometry.scalar_bounds.log_scale_one
      log_yNat_one := hgeometry.scalar_bounds.log_yNat_one
      deep_intervals := hdeep
      cutoff_intervals := hcutoff
      variation_coordinates := hgeometry.variation_coordinates }

/-! ## Eventual six-constant package -/

/-- The geometry, deep-prefix, and cutoff-band connectors supply all six
nonnegative constants and the exact eventual remaining-input certificate
required by the signed exceptional four/five chamber. -/
theorem
    exists_roughCanonicalSignedExceptionalFourFiveRemainingInputs
    (W K0 : Nat) {c deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∃ deepPlus deepHigh deepBroad
        cutoffPlus cutoffHigh cutoffBroad : Real,
      0 <= deepPlus ∧ 0 <= deepHigh ∧ 0 <= deepBroad ∧
      0 <= cutoffPlus ∧ 0 <= cutoffHigh ∧ 0 <= cutoffBroad ∧
      RoughCanonicalSignedExceptionalFourFiveRemainingInputs
        W K0 c deltaStar
        deepPlus deepHigh deepBroad
        cutoffPlus cutoffHigh cutoffBroad := by
  obtain ⟨deepPlus, deepHigh, deepBroad,
      hdeepPlus, hdeepHigh, hdeepBroad, hdeepEventually⟩ :=
    exists_eventually_roughCanonicalSignedExceptionalDeepIntervalEstimates
      K0 hc hdelta hdeltaUpper
  obtain ⟨cutoffPlus, cutoffHigh, cutoffBroad,
      hcutoffPlus, hcutoffHigh, hcutoffBroad, hcutoffEventually⟩ :=
    exists_eventually_roughCanonicalSignedExceptionalCutoffIntervalEstimates
      K0 hc hdelta.le hdeltaUpper
  have hgeometryEventually :=
    eventually_roughCanonicalSignedExceptionalFourFiveGeometryPrecursorAt
      W hdelta.le hdeltaUpper
  refine
    ⟨deepPlus, deepHigh, deepBroad,
      cutoffPlus, cutoffHigh, cutoffBroad,
      hdeepPlus, hdeepHigh, hdeepBroad,
      hcutoffPlus, hcutoffHigh, hcutoffBroad, ?_⟩
  unfold RoughCanonicalSignedExceptionalFourFiveRemainingInputs
  filter_upwards [
      hgeometryEventually, hdeepEventually, hcutoffEventually]
      with n hgeometry hdeep hcutoff
  exact
    roughCanonicalSignedExceptionalFourFiveChamberInputAt_of_precursors
      hgeometry hdeep hcutoff

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSignedExceptionalFourFiveResidualBoundConnector -/
section


/-!
# Unconditional signed exceptional four/five residual bound

The remaining-input connector supplies the six nonnegative interval
constants required by the four/five chamber.  The chamber connector then
supplies its positive variation constant and the eventual signed exceptional
residual estimate.

This file performs only that final existential composition.  Its exported
constant absorbs the deep, cutoff, and variation constants appearing in the
conditional chamber theorem.
-/

open Filter Topology

namespace Erdos390.WholePaper

open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-- The signed exceptional four/five chamber is unconditional once its
geometry, deep-prefix, and cutoff-band precursor connectors are composed. -/
theorem
    exists_eventually_roughCanonicalSignedExceptionalResidualBound_fourFive
    (W K0 : Nat) {c deltaStar beta : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18) :
    ∃ C : Real, 0 <= C ∧
      ∀ᶠ n : Nat in atTop, ∀ p : Nat,
        p.Prime -> W < p -> p <= yNat n ->
        RoughCanonicalSignedExceptionalResidualBound
          n (upperTailLength c n) (K0 + 1) deltaStar
          (roughHeadCompatibleRawWeight
            W n (upperTailLength c n) (K0 + 1)
            (roughHeadBalancedAlpha
              W n (upperTailLength c n) (K0 + 1) beta (L n))
            beta (L n))
          p (C * secondOrderScale n / ((p : Real) * L n)) := by
  obtain ⟨deepPlus, deepHigh, deepBroad,
      cutoffPlus, cutoffHigh, cutoffBroad,
      hdeepPlus, hdeepHigh, hdeepBroad,
      hcutoffPlus, hcutoffHigh, hcutoffBroad, hinputs⟩ :=
    exists_roughCanonicalSignedExceptionalFourFiveRemainingInputs
      W K0 hc hdelta hdeltaUpper
  obtain ⟨Cvariation, hCvariation, hbound⟩ :=
    exists_eventually_roughCanonicalSignedExceptionalResidualBound_of_fourFiveInputs
      (W := W) (K0 := K0) (c := c) (deltaStar := deltaStar)
      (beta := beta) hc hdelta hdeltaUpper
      hdeepPlus hdeepHigh hdeepBroad
      hcutoffPlus hcutoffHigh hcutoffBroad hinputs
  let C :=
    roughCanonicalSignedExceptionalCoreBoundConstant W c deltaStar
      (roughCanonicalFourFiveDeepCoreConstant
        W K0 c beta deepPlus deepHigh deepBroad)
      (roughCanonicalFourFiveCutoffCoreConstant
        W K0 c beta cutoffPlus cutoffHigh cutoffBroad)
      Cvariation
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C]
    exact
      roughCanonicalSignedExceptionalCoreBoundConstant_nonneg
        hc.le hdelta.le
        (roughCanonicalFourFiveDeepCoreConstant_nonneg
          hc.le hdeepPlus hdeepHigh hdeepBroad)
        (roughCanonicalFourFiveCutoffCoreConstant_nonneg
          hc.le hcutoffPlus hcutoffHigh hcutoffBroad)
        hCvariation.le
  · simpa only [C] using hbound

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSelectorDeficitPaperRateClosureConnector -/
section


/-!
# Honest paper-rate closure for the canonical selector deficit

The literal Post-Hfit structured pre-selector is already known to have the
unconditional expansion

`complete signed residual - source/raw defect - placement moment`.

There are two mathematically different changes hidden in the source/raw
defect:

* the actual global source versus the correction installed on guarded
  postcharge pools;
* the guarded postcharge correction versus the older raw-pool correction.

The second change is the guarded/raw defect isolated in
`BankPaperCanonicalGuardedRawCorrectionMomentDefectConnector`.  This file
splits the source/raw defect into those two literal finite differences and
keeps both of them visible.  In particular, no guarded-to-raw equality is
assumed.

The quantitative interface has two layers.  A pointwise theorem combines
the four signed-residual component bounds with paper-rate bounds for the two
implementation defects and the structured-placement moment.  An eventual
theorem closes the exceptional, raw-row-correction, and guard terms from
the existing rate theorems; only the raw signed residual remains as an
analytic input at that layer.  Thus downstream source-specific work can see
exactly which medium-prime estimates remain.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## The two independent implementation defects -/







/-! ## Exact seven-term selector decomposition -/





/-! ## Named remaining paper-rate inputs -/





/-! ## Pointwise paper-rate closure -/

/-- Three successive finite defects add exactly their three constants to a
paper-rate bound. -/
theorem abs_sub_sub_sub_le_scale
    {base defect₁ defect₂ defect₃ scale
      Cbase C₁ C₂ C₃ : Real}
    (hbase : abs base <= Cbase * scale)
    (hdefect₁ : abs defect₁ <= C₁ * scale)
    (hdefect₂ : abs defect₂ <= C₂ * scale)
    (hdefect₃ : abs defect₃ <= C₃ * scale) :
    abs (base - defect₁ - defect₂ - defect₃) <=
      (Cbase + C₁ + C₂ + C₃) * scale := by
  calc
    abs (base - defect₁ - defect₂ - defect₃) <=
        abs (base - defect₁ - defect₂) + abs defect₃ :=
      abs_sub _ _
    _ <= (abs (base - defect₁) + abs defect₂) + abs defect₃ :=
      add_le_add (abs_sub _ _) le_rfl
    _ <= ((abs base + abs defect₁) + abs defect₂) + abs defect₃ :=
      add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ <= ((Cbase * scale + C₁ * scale) + C₂ * scale) +
        C₃ * scale := by
      exact
        add_le_add
          (add_le_add (add_le_add hbase hdefect₁) hdefect₂)
          hdefect₃
    _ = (Cbase + C₁ + C₂ + C₃) * scale := by ring







/-! ## Eventual closure of the generic four-term residual -/





/-- Existing theorems close three of the four generic signed-residual
components.  The signed exceptional constant is existential, the raw-row
constant is explicit, and the guard constant can be any fixed positive
`epsilon`.  Only the balanced raw signed residual bound remains as a
premise. -/
theorem
    exists_eventually_roughCanonicalBalancedCompleteSignedResidualBound_of_raw
    (W K0 depth : Nat) {c deltaStar beta Craw epsilon : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18)
    (hepsilon : 0 < epsilon)
    (hTwoW : 2 <= W) (hprefix : 2 * depth + 1 <= W) :
    ∃ Cexceptional : Real, 0 <= Cexceptional ∧
      ∀ᶠ n : Nat in atTop,
        ∀ (R : BankPaperRealization n
            (upperEndpoint n (upperTailLength c n)))
          (left right : Nat -> Nat) (changed : Finset Nat)
          (certificate : GuardedCentralAnchorCertificate c depth n
            left right changed) (p : Nat),
        (0 <= roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n) ∧
          roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n) <= 1) ->
        (0 <= beta / L n ∧ beta / L n <= 1) ->
        p.Prime -> W < p -> p <= yNat n ->
        RoughCanonicalBalancedRawSignedValuationResidualBound
          W n K0 c beta p
            (Craw * secondOrderScale n / ((p : Real) * L n)) ->
        abs (R.roughCanonicalBalancedCompleteSignedResidual
          W K0 certificate deltaStar beta p) <=
          (Craw + Cexceptional +
              roughCanonicalUniformRawRowCorrectionDensityConstant
                W K0 c beta +
              epsilon) *
            secondOrderScale n / ((p : Real) * L n) := by
  obtain ⟨Cexceptional, hCexceptional, hexceptional⟩ :=
    exists_eventually_roughCanonicalSignedExceptionalResidualBound_fourFive
      W K0 (beta := beta) hc hdelta hdeltaUpper
  have hrow :=
    eventually_roughCanonicalAggregateRawRowCorrectionBound_strictScale
      W K0 (beta := beta) hc hdelta
  have hguard :=
    eventually_roughCanonicalAggregateGuardResidualBound
      hc hepsilon depth W hTwoW hprefix
  refine ⟨Cexceptional, hCexceptional, ?_⟩
  filter_upwards [eventually_gt_atTop 1,
      hexceptional, hrow, hguard]
      with n hn hexceptionalN hrowN hguardN
  intro R left right changed certificate p
    halpha hbeta hp hWp hpY hraw
  have hpReal : (0 : Real) < p := by
    exact_mod_cast hp.pos
  have hscale :
      0 <= secondOrderScale n / ((p : Real) * L n) := by
    exact div_nonneg (secondOrderScale_pos hn).le
      (mul_nonneg hpReal.le (L_pos hn).le)
  have hexceptionalP := hexceptionalN p hp hWp hpY
  have hrowP := hrowN p hp
  have hguardP :=
    hguardN R left right changed certificate deltaStar
      (roughHeadBalancedAlpha W n (upperTailLength c n)
        (K0 + 1) beta (L n))
      beta (K0 + 1) p halpha hbeta hp hWp hpY
  unfold roughCanonicalBalancedCompleteSignedResidual
  unfold RoughCanonicalBalancedRawSignedValuationResidualBound at hraw
  simpa only [mul_div_assoc] using
    (abs_roughCanonicalCompleteSignedResidual_le_scale
      (scale :=
        secondOrderScale n / ((p : Real) * L n))
      (C_raw := Craw) (C_exceptional := Cexceptional)
      (C_row :=
        roughCanonicalUniformRawRowCorrectionDensityConstant
          W K0 c beta)
      (C_guard := epsilon)
      hscale
      (by simpa only [mul_div_assoc] using hraw)
      (by
        simpa only [RoughCanonicalSignedExceptionalResidualBound,
          mul_div_assoc] using hexceptionalP)
      (by
        simpa only [RoughCanonicalAggregateRawRowCorrectionBound,
          mul_div_assoc] using hrowP)
      (by
        simpa only [RoughCanonicalAggregateGuardResidualBound,
          mul_div_assoc] using hguardP))

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalArbitrarySourceSelectorDeficitPaperRateClosureConnector -/
section


/-!
# Selector-deficit paper-rate closure for an arbitrary verified source

The original selector-deficit closure is specialized to the legacy
no-top Post-Hfit source.  The actual Section 8 producer can instead start
from an arbitrary verified source, and in particular from the rounded
frozen-top source.  This file transports the exact residual bookkeeping to
that interface without identifying either source with the legacy selector.

For a supplied `sourceSelector`, its raw-correction defect splits
unconditionally into

* the source moment minus the implemented guarded postcharge correction;
* the guarded postcharge correction minus the older raw-pool correction.

After structured placement this gives the same seven visible terms as in
the legacy closure: the four complete-residual terms, the two implementation
defects, and the placement moment.  The quantitative theorem deliberately
retains all three implementation bounds as inputs.
-/

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Source-parametric correction defects -/



/-- For every source, its source-to-raw defect is exactly the sum of the
source-to-guarded and guarded-to-raw defects. -/
theorem
    roughCanonicalSourceRawCorrectionValuationDefect_eq_sourceToGuarded_add_guardedRaw
    {c : Real} {depth n W K : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (sourceSelector : Nat -> Real) (p : Nat) :
    roughCanonicalSourceRawCorrectionValuationDefect
        (W := W) (K := K)
        R certificate deltaStar alpha beta ell sourceSelector p =
      roughCanonicalSourceToGuardedCorrectionValuationDefect
          (W := W) (K := K)
          R certificate deltaStar alpha beta ell sourceSelector p +
        R.roughCanonicalAggregateGuardedRawCorrectionValuationDefect
          certificate deltaStar W K alpha beta ell p := by
  unfold roughCanonicalSourceRawCorrectionValuationDefect
  unfold roughCanonicalSourceToGuardedCorrectionValuationDefect
  unfold roughCanonicalAggregateGuardedRawCorrectionValuationDefect
  ring

/-! ## A named source-parametric complete residual -/



/-- At balanced depth `K0 + 1`, the parameterized residual is exactly the
balanced residual already closed by the existing eventual rate theorem. -/
theorem roughCanonicalParameterizedCompleteSignedResidual_eq_balanced
    {c : Real} {depth n : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (W K0 : Nat)
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar beta : Real) (p : Nat) :
    R.roughCanonicalParameterizedCompleteSignedResidual
        W (K0 + 1) certificate deltaStar
          (roughHeadBalancedAlpha W n (upperTailLength c n)
            (K0 + 1) beta (L n))
          beta (L n) p =
      R.roughCanonicalBalancedCompleteSignedResidual
        W K0 certificate deltaStar beta p := by
  unfold roughCanonicalParameterizedCompleteSignedResidual
  unfold roughCanonicalBalancedCompleteSignedResidual
  rfl

/-! ## Exact seven-term identity for an arbitrary source -/

/-- Exact selector-deficit decomposition for the arbitrary-source
Post-Hfit preselector.  No source ledger and no source identification is
assumed. -/
theorem
    bankPaperCanonicalPostHfitStructuredPreSelectorOfSource_deficit_eq_completeSignedResidual_sub_sourceToGuardedDefect_sub_guardedRawDefect_sub_moment
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    {c : Real} {depth K : Nat}
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar betaProt alpha beta ell : Real)
    (sourceSelector : Nat -> Real)
    (placementSeed : B.sampleData.Sample -> Real)
    (p : Nat)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar K 1)
    (htarget : BankPaperCanonicalSignedResidualTargetLedger
      R certificate deltaStar p) :
    bankPaperCanonicalSelectorValuationDeficit R certificate
        (R.paperFixedExceptionalFactors deltaStar)
        (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
        (bankPaperCanonicalPostHfitStructuredPreSelectorOfSource (K := K)
          B R certificate deltaStar betaProt
            sourceSelector placementSeed) p =
      R.roughCanonicalParameterizedCompleteSignedResidual
          B.sampleData.W K certificate deltaStar alpha beta ell p -
        roughCanonicalSourceToGuardedCorrectionValuationDefect
          (W := B.sampleData.W) (K := K)
          R certificate deltaStar alpha beta ell sourceSelector p -
        R.roughCanonicalAggregateGuardedRawCorrectionValuationDefect
          certificate deltaStar B.sampleData.W K alpha beta ell p -
        bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment
          (K := K) B R certificate deltaStar betaProt
            sourceSelector placementSeed p := by
  unfold bankPaperCanonicalPostHfitStructuredPreSelectorOfSource
  unfold roughCanonicalParameterizedCompleteSignedResidual
  rw [
    bankPaperCanonicalStructuredPreSelector_deficit_eq_completeSignedResidual_sub_sourceDefect_sub_moment
      B R certificate deltaStar betaProt alpha beta ell
        sourceSelector placementSeed p hactiveSmooth htarget,
    roughCanonicalSourceRawCorrectionValuationDefect_eq_sourceToGuarded_add_guardedRaw
      (W := B.sampleData.W) (K := K)
      R certificate deltaStar alpha beta ell sourceSelector p]
  ring



/-! ## Quantitative arbitrary-source interface -/





/-! ## Frozen-top balanced specialization -/

/-- Exact balanced seven-term identity for the rounded frozen-top source.
The source occurs literally on both implementation terms; no equality with
the legacy no-top selector is used. -/
theorem
    bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector_deficit_eq_balancedCompleteSignedResidual_sub_sourceToGuardedDefect_sub_guardedRawDefect_sub_moment
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth : Nat} (K0 : Nat)
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (T : BarycentricTarget B.sampleData)
    (deltaStar betaProt betaAct qTilde : Real)
    (placementSeed : B.sampleData.Sample -> Real)
    (p : Nat)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar (K0 + 1) 1)
    (htarget : BankPaperCanonicalSignedResidualTargetLedger
      R certificate deltaStar p) :
    bankPaperCanonicalSelectorValuationDeficit R certificate
        (R.paperFixedExceptionalFactors deltaStar)
        (R.roughCanonicalGuardedCandidateSet certificate deltaStar (K0 + 1))
        (bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector
          (K := K0 + 1) B R certificate T deltaStar betaProt
            (bankPaperCanonicalPostHfitBalancedAlpha
              B c K0 betaProt betaAct)
            (betaProt + betaAct) qTilde placementSeed) p =
      R.roughCanonicalBalancedCompleteSignedResidual
          B.sampleData.W K0 certificate deltaStar
            (betaProt + betaAct) p -
        roughCanonicalSourceToGuardedCorrectionValuationDefect
          (W := B.sampleData.W) (K := K0 + 1)
          R certificate deltaStar
            (bankPaperCanonicalPostHfitBalancedAlpha
              B c K0 betaProt betaAct)
            (betaProt + betaAct) B.L
            (bankPaperCanonicalTopFrozenRoundedSourceSelector
              (K := K0 + 1) B R certificate T deltaStar betaProt
                (bankPaperCanonicalPostHfitBalancedAlpha
                  B c K0 betaProt betaAct)
                (betaProt + betaAct) qTilde) p -
        R.roughCanonicalAggregateGuardedRawCorrectionValuationDefect
          certificate deltaStar B.sampleData.W (K0 + 1)
            (bankPaperCanonicalPostHfitBalancedAlpha
              B c K0 betaProt betaAct)
            (betaProt + betaAct) B.L p -
        bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment
          (K := K0 + 1) B R certificate deltaStar betaProt
            (bankPaperCanonicalTopFrozenRoundedSourceSelector
              (K := K0 + 1) B R certificate T deltaStar betaProt
                (bankPaperCanonicalPostHfitBalancedAlpha
                  B c K0 betaProt betaAct)
                (betaProt + betaAct) qTilde)
            placementSeed p := by
  unfold bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector
  rw [
    bankPaperCanonicalPostHfitStructuredPreSelectorOfSource_deficit_eq_completeSignedResidual_sub_sourceToGuardedDefect_sub_guardedRawDefect_sub_moment
      B R certificate deltaStar betaProt
        (bankPaperCanonicalPostHfitBalancedAlpha
          B c K0 betaProt betaAct)
        (betaProt + betaAct) B.L
        (bankPaperCanonicalTopFrozenRoundedSourceSelector
          (K := K0 + 1) B R certificate T deltaStar betaProt
            (bankPaperCanonicalPostHfitBalancedAlpha
              B c K0 betaProt betaAct)
            (betaProt + betaAct) qTilde)
        placementSeed p hactiveSmooth htarget,
    bankPaperCanonicalPostHfitBalancedAlpha,
    show B.L = L B.sampleData.n by rfl,
    roughCanonicalParameterizedCompleteSignedResidual_eq_balanced]



/-- Balanced complete-residual closure plus the three literal frozen-top
implementation bounds gives the final selector-deficit paper rate. -/
theorem
    abs_bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector_deficit_le_scale_of_balancedComplete_and_implementation
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth : Nat} (K0 : Nat)
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (T : BarycentricTarget B.sampleData)
    (deltaStar betaProt betaAct qTilde : Real)
    (placementSeed : B.sampleData.Sample -> Real)
    (p : Nat)
    (scale Ccomplete Csource CguardedRaw Cplacement : Real)
    (hactiveSmooth :
      bankPaperCanonicalStructuredActiveValues B.sampleData ⊆
        R.roughCanonicalGuardedRow certificate deltaStar (K0 + 1) 1)
    (htarget : BankPaperCanonicalSignedResidualTargetLedger
      R certificate deltaStar p)
    (hcomplete :
      abs (R.roughCanonicalBalancedCompleteSignedResidual
        B.sampleData.W K0 certificate deltaStar
          (betaProt + betaAct) p) <=
        Ccomplete * scale)
    (himplementation :
      BankPaperCanonicalTopFrozenRoundedMediumPrimeImplementationRateInputs
        B K0 R certificate T deltaStar betaProt betaAct qTilde
          placementSeed p scale Csource CguardedRaw Cplacement) :
    abs
      (bankPaperCanonicalSelectorValuationDeficit R certificate
        (R.paperFixedExceptionalFactors deltaStar)
        (R.roughCanonicalGuardedCandidateSet certificate deltaStar (K0 + 1))
        (bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector
          (K := K0 + 1) B R certificate T deltaStar betaProt
            (bankPaperCanonicalPostHfitBalancedAlpha
              B c K0 betaProt betaAct)
            (betaProt + betaAct) qTilde placementSeed) p) <=
      (Ccomplete + Csource + CguardedRaw + Cplacement) * scale := by
  rcases himplementation with
    ⟨hsource, hguardedRaw, hplacement⟩
  rw [
    bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector_deficit_eq_balancedCompleteSignedResidual_sub_sourceToGuardedDefect_sub_guardedRawDefect_sub_moment
      B K0 R certificate T deltaStar betaProt betaAct qTilde
        placementSeed p hactiveSmooth htarget]
  exact abs_sub_sub_sub_le_scale
    hcomplete hsource hguardedRaw hplacement

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalImplementationDefectRateReductionConnector -/
section


/-!
# Quantitative reduction of the two selector implementation defects

The selector-deficit closure leaves two implementation terms:

* the actual Post-Hfit source moment minus the correction installed on the
  guarded nonsmooth pools;
* that guarded correction minus the older correction on raw pools.

This file reduces both terms without identifying either pair of moments by
fiat.  The first defect is partitioned by complete rough rows.  The already
proved pointwise formula for the global source kills every nonsmooth row,
so only the literal smooth-row defect remains.  The second defect is bounded
by the exact two rowwise quantities from the guarded/raw defect formula:
the normalized pool-moment shift and the postcharge numerator shift.

The finite guard census is used once more to bound the latter numerator
shift by `1 + 3 M` whenever the raw row coordinates have absolute value at
most `M`.  Thus any later analytic estimate sees the precise pool-moment
input that is still required rather than an unjustified reindex.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit

noncomputable section

namespace BankPaperRealization

/-! ## Row partition of the source-to-guarded defect -/



/-- The nonexceptional filter does nothing inside a row whose label is
nonexceptional. -/
theorem completeRoughRowFiber_nonexceptionalGuarded_eq_guardedRow
    {c : Real} {depth n K label : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar : Real)
    (hlabel :
      ¬ RoughCanonicalExceptionalLabel n deltaStar label) :
    completeRoughRowFiber (yNat n)
        (R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
          deltaStar K) label =
      R.roughCanonicalGuardedRow certificate deltaStar K label := by
  classical
  ext a
  constructor
  · intro ha
    have haData := mem_completeRoughRowFiber.mp ha
    have haNonexceptional :=
      (R.mem_roughCanonicalNonexceptionalGuardedCandidateSet
        certificate deltaStar).1 haData.1
    exact mem_completeRoughRowFiber.mpr
      ⟨haNonexceptional.1, haData.2⟩
  · intro ha
    have haData := mem_completeRoughRowFiber.mp ha
    apply mem_completeRoughRowFiber.mpr
    refine ⟨(R.mem_roughCanonicalNonexceptionalGuardedCandidateSet
      certificate deltaStar).2 ⟨haData.1, ?_⟩, haData.2⟩
    simpa only [haData.2] using hlabel

/-- The nonexceptional filtered row is empty at an exceptional label. -/
theorem completeRoughRowFiber_nonexceptionalGuarded_eq_empty
    {c : Real} {depth n K label : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar : Real)
    (hlabel : RoughCanonicalExceptionalLabel n deltaStar label) :
    completeRoughRowFiber (yNat n)
        (R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
          deltaStar K) label = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have haData := mem_completeRoughRowFiber.mp ha
  have haNonexceptional :=
    (R.mem_roughCanonicalNonexceptionalGuardedCandidateSet
      certificate deltaStar).1 haData.1
  exact haNonexceptional.2 (by simpa only [haData.2] using hlabel)

/-- Pure finite algebra: source minus a correction summed over active raw
labels is the sum of the displayed row defects over every attained raw
label. -/
theorem roughCanonicalSourceValuationCorrectionMoment_sub_guardedCorrection_eq_sum_rowDefects
    {c : Real} {depth n W K p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (selector : Nat -> Real) (guardedCorrection : Nat -> Real) :
    roughCanonicalSourceValuationCorrectionMoment
        (W := W) (K := K)
        R certificate deltaStar alpha beta ell selector p -
      (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
          (upperTailLength c n) K deltaStar,
        guardedCorrection label) =
      ∑ label ∈ completeRoughLabelSet (yNat n)
          (roughRawCandidateSet n (upperTailLength c n) K),
        R.roughCanonicalSourceGuardedRowValuationDefectAtLabel
          certificate deltaStar K selector
          (roughHeadCompatibleRawWeight W n (upperTailLength c n) K
            alpha beta ell)
          guardedCorrection p label := by
  classical
  let labels :=
    completeRoughLabelSet (yNat n)
      (roughRawCandidateSet n (upperTailLength c n) K)
  have hguardedLabels :
      completeRoughLabelSet (yNat n)
          (R.roughCanonicalGuardedCandidateSet certificate deltaStar K) ⊆
        labels := by
    intro label hlabel
    obtain ⟨a, ha, halabel⟩ := mem_completeRoughLabelSet.mp hlabel
    exact mem_completeRoughLabelSet.mpr
      ⟨a,
        R.roughCanonicalGuardedCandidateSet_subset_rawCandidateSet
          certificate deltaStar K ha,
        halabel⟩
  have hnonexceptionalLabels :
      completeRoughLabelSet (yNat n)
          (R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
            deltaStar K) ⊆ labels := by
    intro label hlabel
    obtain ⟨a, ha, halabel⟩ := mem_completeRoughLabelSet.mp hlabel
    have haGuarded :=
      ((R.mem_roughCanonicalNonexceptionalGuardedCandidateSet
        certificate deltaStar).1 ha).1
    exact mem_completeRoughLabelSet.mpr
      ⟨a,
        R.roughCanonicalGuardedCandidateSet_subset_rawCandidateSet
          certificate deltaStar K haGuarded,
        halabel⟩
  unfold roughCanonicalSourceValuationCorrectionMoment
  rw [sum_eq_sum_completeRoughRowFibers_of_labelSet_subset
      (yNat n)
      (R.roughCanonicalGuardedCandidateSet certificate deltaStar K)
      labels
      (fun a => selector a * (a.factorization p : Real))
      hguardedLabels,
    sum_eq_sum_completeRoughRowFibers_of_labelSet_subset
      (yNat n)
      (R.roughCanonicalNonexceptionalGuardedCandidateSet certificate
        deltaStar K)
      labels
      (fun a =>
        roughHeadCompatibleRawWeight W n (upperTailLength c n) K
          alpha beta ell a * (a.factorization p : Real))
      hnonexceptionalLabels]
  unfold roughCanonicalActiveRawCorrectionLabels
  rw [Finset.sum_filter]
  simp only [labels, roughCanonicalGuardedRow,
    roughCanonicalSourceGuardedRowValuationDefectAtLabel,
    Finset.sum_sub_distrib]

/-! ## Post-Hfit specialization and nonsmooth cancellation -/

















/-! ## Rowwise guarded/raw rate majorant -/































/-! ## The finite numerator-shift estimate already available from guards -/



/-! ## Direct connector to the existing implementation-rate package -/







end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalTopFrozenImplementationRateReductionConnector -/
section


/-!
# Literal implementation-rate reductions for the rounded frozen-top source

The balanced selector-deficit identity for the rounded frozen-top source
contains three implementation terms.  This file connects each of them to
the strongest already justified finite reduction, without identifying the
frozen-top source with the older no-top source.

* The source-to-guarded defect is partitioned into complete rough rows.
  Every nonsmooth row cancels for the literal frozen-top selector, leaving
  exactly one guarded smooth-row defect.
* The guarded/raw defect is source-independent, so its existing rowwise
  pool-moment and numerator-shift majorant applies literally.
* A second two-zero-cell rebalance has the existing uniform-cell valuation
  moment whenever the retained outside part of the frozen-top source agrees
  with its old tagged seed on occupied active coordinates.  That compatibility
  is stated explicitly; it is not inferred by confusing the top source with
  the legacy source.

The only quantitative inputs left by the final constructor are therefore
the smooth-row mismatch, the guarded/raw rowwise majorant, the two uniform
cell valuation means, and the absolute two-cell mass budget.
-/

open Filter
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Source-parametric nonsmooth cancellation -/



/-- The arbitrary source-to-guarded defect is exactly the sum of the
postcharge row defects over attained raw labels. -/
theorem
    roughCanonicalSourceToGuardedCorrectionValuationDefect_eq_sum_postchargeRowDefects
    {c : Real} {depth n W K p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (sourceSelector : Nat -> Real) :
    roughCanonicalSourceToGuardedCorrectionValuationDefect
        (W := W) (K := K)
        R certificate deltaStar alpha beta ell sourceSelector p =
      ∑ label ∈ completeRoughLabelSet (yNat n)
          (roughRawCandidateSet n (upperTailLength c n) K),
        R.roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel
          certificate deltaStar W K alpha beta ell
            sourceSelector p label := by
  simpa only [
    roughCanonicalSourceToGuardedCorrectionValuationDefect,
    roughCanonicalAggregateGuardedPostchargeRowCorrection,
    roughCanonicalGuardedPostchargeRowCorrectionValuationMomentAtLabel,
    roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel] using
    (R.roughCanonicalSourceValuationCorrectionMoment_sub_guardedCorrection_eq_sum_rowDefects
      certificate deltaStar alpha beta ell sourceSelector
      (fun rowLabel =>
        R.roughCanonicalGuardedPostchargeRowCorrectionValuationMomentAtLabel
          certificate deltaStar W K rowLabel alpha beta ell p))

/-- An active nonexceptional nonsmooth row contributes zero whenever the
source is pointwise the guarded postcharge corrected weight on that row. -/
theorem
    roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel_eq_zero_of_active
    {c : Real} {depth n W K label p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (sourceSelector : Nat -> Real)
    (hactive : RoughCanonicalActiveNonexceptionalLabel n deltaStar label)
    (hsource : ∀ a ∈
      R.roughCanonicalGuardedRow certificate deltaStar K label,
      sourceSelector a =
        R.roughCanonicalGuardedPostchargeRowCorrectedWeight certificate
          deltaStar W K label alpha beta ell a) :
    R.roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel
        certificate deltaStar W K alpha beta ell sourceSelector
          p label = 0 := by
  classical
  have hnotExceptional :
      ¬ RoughCanonicalExceptionalLabel n deltaStar label :=
    not_lt_of_ge hactive.2
  have hsourceMoment :
      (∑ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
        sourceSelector a * (a.factorization p : Real)) =
        ∑ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
          R.roughCanonicalGuardedPostchargeRowCorrectedWeight certificate
              deltaStar W K label alpha beta ell a *
            (a.factorization p : Real) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [hsource a ha]
  unfold roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel
  unfold roughCanonicalSourceGuardedRowValuationDefectAtLabel
  rw [
    R.completeRoughRowFiber_nonexceptionalGuarded_eq_guardedRow
      certificate deltaStar hnotExceptional,
    if_pos hactive,
    hsourceMoment,
    R.sum_guardedPostchargeRowCorrectedWeight_mul_factorization_eq
      certificate deltaStar alpha beta ell]
  unfold
    roughCanonicalGuardedPostchargeRowCorrectionValuationMomentAtLabel
  ring

/-- An exceptional nonsmooth row contributes zero whenever the source is
pointwise zero there.  The nonexceptional baseline row is then empty and no
active correction is installed. -/
theorem
    roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel_eq_zero_of_exceptional
    {c : Real} {depth n W K label p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (sourceSelector : Nat -> Real)
    (_hlabel : label ≠ 1)
    (hexceptional : RoughCanonicalExceptionalLabel n deltaStar label)
    (hsource : ∀ a ∈
      R.roughCanonicalGuardedRow certificate deltaStar K label,
      sourceSelector a = 0) :
    R.roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel
        certificate deltaStar W K alpha beta ell sourceSelector
          p label = 0 := by
  classical
  have hnotActive :
      ¬ RoughCanonicalActiveNonexceptionalLabel n deltaStar label := by
    intro hactive
    exact (not_lt_of_ge hactive.2) hexceptional
  have hsourceMoment :
      (∑ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
        sourceSelector a * (a.factorization p : Real)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [hsource a ha, zero_mul]
  unfold roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel
  unfold roughCanonicalSourceGuardedRowValuationDefectAtLabel
  rw [
    R.completeRoughRowFiber_nonexceptionalGuarded_eq_empty
      certificate deltaStar hexceptional,
    Finset.sum_empty, if_neg hnotActive, hsourceMoment]
  ring



/-- If a source is the corrected weight on every active nonsmooth row and
zero on every exceptional nonsmooth row, its full source-to-guarded defect
is exactly its smooth-row defect. -/
theorem
    roughCanonicalSourceToGuardedCorrectionValuationDefect_eq_smooth_of_nonsmooth
    {c : Real} {depth n W K p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell : Real)
    (sourceSelector : Nat -> Real)
    (hactiveSource : ∀ label,
      RoughCanonicalActiveNonexceptionalLabel n deltaStar label ->
      ∀ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
        sourceSelector a =
          R.roughCanonicalGuardedPostchargeRowCorrectedWeight certificate
            deltaStar W K label alpha beta ell a)
    (hexceptionalSource : ∀ label,
      label ≠ 1 ->
      RoughCanonicalExceptionalLabel n deltaStar label ->
      ∀ a ∈ R.roughCanonicalGuardedRow certificate deltaStar K label,
        sourceSelector a = 0) :
    roughCanonicalSourceToGuardedCorrectionValuationDefect
        (W := W) (K := K)
        R certificate deltaStar alpha beta ell sourceSelector p =
      R.roughCanonicalSmoothSourceToGuardedValuationDefect
        certificate deltaStar W K alpha beta ell sourceSelector p := by
  classical
  rw [
    R.roughCanonicalSourceToGuardedCorrectionValuationDefect_eq_sum_postchargeRowDefects
      certificate deltaStar alpha beta ell sourceSelector]
  unfold roughCanonicalSmoothSourceToGuardedValuationDefect
  let labels :=
    completeRoughLabelSet (yNat n)
      (roughRawCandidateSet n (upperTailLength c n) K)
  have hnonsmooth :
      ∀ label ∈ labels, label ≠ 1 ->
        R.roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel
          certificate deltaStar W K alpha beta ell sourceSelector
            p label = 0 := by
    intro label _hlabel hlabel
    rcases roughCanonical_activeNonexceptional_or_exceptional
        (n := n) (deltaStar := deltaStar) hlabel with
      hactive | hexceptional
    · exact
        R.roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel_eq_zero_of_active
          certificate deltaStar alpha beta ell sourceSelector hactive
            (hactiveSource label hactive)
    · exact
        R.roughCanonicalPostchargeSourceGuardedRowValuationDefectAtLabel_eq_zero_of_exceptional
          certificate deltaStar alpha beta ell sourceSelector
            hlabel hexceptional
              (hexceptionalSource label hlabel hexceptional)
  by_cases hsmooth : 1 ∈ labels
  · rw [if_pos (by simpa only [labels] using hsmooth)]
    exact Finset.sum_eq_single 1
      (fun label hlabel hlabelNe =>
        hnonsmooth label hlabel hlabelNe)
      (fun hsmoothNotMem => (hsmoothNotMem hsmooth).elim)
  · rw [if_neg (by simpa only [labels] using hsmooth)]
    apply Finset.sum_eq_zero
    intro label hlabel
    exact hnonsmooth label hlabel (fun hlabelOne => by
      subst label
      exact hsmooth hlabel)

/-! ## Literal rounded frozen-top source reduction -/



/-- Exact frozen-top reduction: all nonsmooth rows cancel for the literal
selector, and no equality with the legacy selector is used. -/
theorem
    roughCanonicalTopFrozenRoundedSourceToGuardedCorrectionValuationDefect_eq_smooth
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth : Nat} (K0 : Nat)
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (T : BarycentricTarget B.sampleData)
    (deltaStar betaProt betaAct qTilde : Real)
    (p : Nat) :
    roughCanonicalSourceToGuardedCorrectionValuationDefect
        (W := B.sampleData.W) (K := K0 + 1)
        R certificate deltaStar
          (bankPaperCanonicalPostHfitBalancedAlpha
            B c K0 betaProt betaAct)
          (betaProt + betaAct) B.L
          (bankPaperCanonicalTopFrozenRoundedSourceSelector
            (K := K0 + 1) B R certificate T deltaStar betaProt
              (bankPaperCanonicalPostHfitBalancedAlpha
                B c K0 betaProt betaAct)
              (betaProt + betaAct) qTilde) p =
      roughCanonicalTopFrozenRoundedSmoothSourceToGuardedValuationDefect
        B K0 R certificate T deltaStar betaProt betaAct qTilde p := by
  unfold roughCanonicalTopFrozenRoundedSmoothSourceToGuardedValuationDefect
  apply
    R.roughCanonicalSourceToGuardedCorrectionValuationDefect_eq_smooth_of_nonsmooth
      certificate deltaStar
        (bankPaperCanonicalPostHfitBalancedAlpha
          B c K0 betaProt betaAct)
        (betaProt + betaAct) B.L
        (bankPaperCanonicalTopFrozenRoundedSourceSelector
          (K := K0 + 1) B R certificate T deltaStar betaProt
            (bankPaperCanonicalPostHfitBalancedAlpha
              B c K0 betaProt betaAct)
            (betaProt + betaAct) qTilde)
  · intro label hactive a ha
    simpa only [bankPaperCanonicalTopFrozenRoundedSourceSelector] using
      (bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop_apply_of_mem_nonsmoothRow
        (K := K0 + 1) B R certificate deltaStar betaProt
          (bankPaperCanonicalPostHfitBalancedAlpha
            B c K0 betaProt betaAct)
          (betaProt + betaAct)
          (bankPaperCanonicalTopFrozenRoundedActiveSeed (K := K0 + 1)
            B R certificate T deltaStar betaProt
              (bankPaperCanonicalPostHfitBalancedAlpha
                B c K0 betaProt betaAct) qTilde)
          hactive ha)
  · intro label hlabel hexceptional a ha
    simpa only [bankPaperCanonicalTopFrozenRoundedSourceSelector] using
      (bankPaperCanonicalGlobalCorrectedSourceSelectorWithTop_apply_of_mem_exceptionalNonsmoothRow
        (K := K0 + 1) B R certificate deltaStar betaProt
          (bankPaperCanonicalPostHfitBalancedAlpha
            B c K0 betaProt betaAct)
          (betaProt + betaAct)
          (bankPaperCanonicalTopFrozenRoundedActiveSeed (K := K0 + 1)
            B R certificate T deltaStar betaProt
              (bankPaperCanonicalPostHfitBalancedAlpha
                B c K0 betaProt betaAct) qTilde)
          hlabel hexceptional ha)



/-- A bound for the surviving smooth row is a bound for the literal
frozen-top source-to-guarded defect. -/
theorem
    abs_roughCanonicalTopFrozenRoundedSourceToGuardedCorrectionValuationDefect_le_of_smooth
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth : Nat} (K0 : Nat)
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (T : BarycentricTarget B.sampleData)
    (deltaStar betaProt betaAct qTilde : Real)
    (p : Nat) (bound : Real)
    (hsmooth :
      RoughCanonicalTopFrozenRoundedSmoothSourceToGuardedValuationDefectBound
        B K0 R certificate T deltaStar betaProt betaAct qTilde p bound) :
    abs
      (roughCanonicalSourceToGuardedCorrectionValuationDefect
        (W := B.sampleData.W) (K := K0 + 1)
        R certificate deltaStar
          (bankPaperCanonicalPostHfitBalancedAlpha
            B c K0 betaProt betaAct)
          (betaProt + betaAct) B.L
          (bankPaperCanonicalTopFrozenRoundedSourceSelector
            (K := K0 + 1) B R certificate T deltaStar betaProt
              (bankPaperCanonicalPostHfitBalancedAlpha
                B c K0 betaProt betaAct)
              (betaProt + betaAct) qTilde) p) <=
      bound := by
  rw [
    roughCanonicalTopFrozenRoundedSourceToGuardedCorrectionValuationDefect_eq_smooth
      B K0 R certificate T deltaStar betaProt betaAct qTilde p]
  exact hsmooth

/-! ## The two literal non-placement defect inputs -/





/-- Direct aggregate variant of the implementation-input constructor.
This is the appropriate interface when the guarded/raw defect has been
estimated after summing the rows, without imposing the stronger rowwise
majorant used by
`bankPaperCanonicalTopFrozenRoundedMediumPrimeImplementationRateInputs_of_defectReductions`. -/
theorem
    bankPaperCanonicalTopFrozenRoundedMediumPrimeImplementationRateInputs_of_smooth_aggregateGuardedRaw_and_placement
    {P : Finset Nat} {Band : Type*}
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData (PaperHeadSimplex.Tag P) Band)
    {c : Real} {depth : Nat} (K0 : Nat)
    (R : BankPaperRealization B.sampleData.n
      (upperEndpoint B.sampleData.n
        (upperTailLength c B.sampleData.n)))
    (certificate : GuardedCentralAnchorCertificate c depth B.sampleData.n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (T : BarycentricTarget B.sampleData)
    (deltaStar betaProt betaAct qTilde : Real)
    (placementSeed : B.sampleData.Sample -> Real)
    (p : Nat) (scale Csource CguardedRaw Cplacement : Real)
    (hsmooth :
      RoughCanonicalTopFrozenRoundedSmoothSourceToGuardedValuationDefectBound
        B K0 R certificate T deltaStar betaProt betaAct qTilde p
          (Csource * scale))
    (hguardedRaw :
      abs
        (R.roughCanonicalAggregateGuardedRawCorrectionValuationDefect
          certificate deltaStar B.sampleData.W (K0 + 1)
          (bankPaperCanonicalPostHfitBalancedAlpha
            B c K0 betaProt betaAct)
          (betaProt + betaAct) B.L p) <=
        CguardedRaw * scale)
    (hplacement :
      abs
        (bankPaperCanonicalGuardedStructuredAdditivePlacementValuationMoment
          (K := K0 + 1) B R certificate deltaStar betaProt
          (bankPaperCanonicalTopFrozenRoundedSourceSelector
            (K := K0 + 1) B R certificate T deltaStar betaProt
              (bankPaperCanonicalPostHfitBalancedAlpha
                B c K0 betaProt betaAct)
              (betaProt + betaAct) qTilde)
          placementSeed p) <=
        Cplacement * scale) :
    BankPaperCanonicalTopFrozenRoundedMediumPrimeImplementationRateInputs
      B K0 R certificate T deltaStar betaProt betaAct qTilde
        placementSeed p scale Csource CguardedRaw Cplacement := by
  refine ⟨?_, hguardedRaw, hplacement⟩
  exact
    abs_roughCanonicalTopFrozenRoundedSourceToGuardedCorrectionValuationDefect_le_of_smooth
      B K0 R certificate T deltaStar betaProt betaAct qTilde
        p (Csource * scale) hsmooth

/-! ## Source-parametric two-zero placement moment -/





/-! ## Literal frozen-top placement specialization -/











/-! ## Complete three-input constructor -/



end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalTopFrozenSmoothFeasibilityConnector -/
section


/-!
# Smooth-row feasibility for the frozen-top source

The classification theorem for the frozen-top source leaves one local
premise on complete rough label `1`.  This file discharges that premise for
the literal scaled active seed.

There are two elementary points.

* At a surviving smooth coordinate in the broad lower block, the protected
  layer is exactly the raw head-compatible weight.  If the coordinate is
  head-free it lies in the guarded smooth correction pool; otherwise both
  weights vanish.
* Away from the structured active image the ambient scaled seed vanishes.
  On the image, the existing
  `BankPaperCanonicalStructuredAdditivePlacementCapacity` is precisely the
  required upper bound.

Thus the only geometric input is that the structured active values lie in
the broad lower block.  This is the finite form of the strict physical
upper-endpoint gap already used in the canonical Section 8 geometry.
-/

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus

noncomputable section

namespace BankPaperRealization

/-! ## Broad support from the physical endpoint gap -/

/-- The same strict upper-endpoint gap used by the canonical Section 8
geometry puts every structured sample value in the broad lower block.

This is stated separately because the earlier geometry projection exports
smooth-row support but only exports guarded-broad membership for the two
zero-head cells. -/
theorem
    bankPaperCanonicalStructuredValue_mem_roughBroadLowerBlock_of_physicalIntervals
    {Head Band : Type*} [Fintype Head] [DecidableEq Head]
    [Fintype Band] [DecidableEq Band]
    (B : BridgeData Head Band)
    (I : PhysicalIntervals) (h K : Nat)
    (hlowerOne : ∀ sigma, 1 <= I.lower sigma)
    (hupperTwo : ∀ sigma, I.upper sigma <= 2)
    (hlo : ∀ sigma, B.sampleData.lo sigma =
      physicalBound (I.lower sigma) B.sampleData.n)
    (hhi : ∀ sigma, B.sampleData.hi sigma =
      physicalBound (I.upper sigma) B.sampleData.n)
    (hupperBroad : ∀ sigma,
      physicalBound (I.upper sigma) B.sampleData.n <=
        2 * B.sampleData.n - K * h) :
    ∀ m : B.sampleData.Sample,
      B.sampleData.value m ∈
        roughBroadLowerBlock B.sampleData.n h K := by
  have hbounds :=
    bankPaperCanonicalStructuredValue_bounds_of_physicalIntervals
      B I hlowerOne hupperTwo hlo hhi
  intro m
  rw [roughBroadLowerBlock, Finset.mem_Ioc]
  refine ⟨hbounds.1 m, ?_⟩
  calc
    B.sampleData.value m <=
        B.sampleData.hi (B.sampleData.cellOf m).2 :=
      B.sampleData.value_le_hi m
    _ = physicalBound (I.upper (B.sampleData.cellOf m).2)
          B.sampleData.n :=
      hhi (B.sampleData.cellOf m).2
    _ <= 2 * B.sampleData.n - K * h :=
      hupperBroad (B.sampleData.cellOf m).2

/-! ## Identification of the protected layer on the broad smooth row -/



/-! ## The atomic smooth-row premise -/



/-! ## Full finite feasibility -/





end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalBalancedRawSignedValuationResidualBoundConnector -/
section


/-!
# The balanced raw signed valuation residual

The raw signed residual is the one generic term left as a premise in the
four-term paper-rate closure.  This file proves it directly from the
elementary fixed-modulus interval count.

For a fixed prime `p`, every valuation is expanded into the indicators of
`p ^ k` divisibility.  At one exponent, the upper interval has endpoint
error less than one, while each of the two head-free lower intervals has
error at most `roughHeadModulus W + 1`.  The three real-length main terms
cancel exactly by `roughHeadBalancedAlpha_length_normalization`.

The resulting finite bound is logarithmic in the physical endpoint.  The
last section absorbs that logarithm uniformly for `p <= yNat n` into the
paper scale `secondOrderScale n / (p * L n)`.
-/

open Filter Topology
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

/-! ## Valuations as finite prime-power column sums -/









/-! ## The literal one-column residual -/













/-! ## Fixed constants for the balanced point -/



theorem roughCanonicalBalancedRawPrimePowerColumnConstant_nonneg
    (W K0 : Nat) {c beta : Real} (hc : 0 < c) :
    0 <= roughCanonicalBalancedRawPrimePowerColumnConstant
      W K0 c beta := by
  unfold roughCanonicalBalancedRawPrimePowerColumnConstant
  have hAlpha :
      0 <= roughBalancedAlphaConstant W K0 c beta :=
    roughBalancedAlphaConstant_nonneg W K0 (beta := beta) hc
  positivity



theorem roughCanonicalBalancedRawSignedValuationConstant_nonneg
    (W K0 : Nat) {c beta : Real} (hc : 0 < c) :
    0 <= roughCanonicalBalancedRawSignedValuationConstant
      W K0 c beta := by
  unfold roughCanonicalBalancedRawSignedValuationConstant
  exact mul_nonneg
    (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
    (roughCanonicalBalancedRawPrimePowerColumnConstant_nonneg
      W K0 hc)





/-! ## Eventual paper-rate absorption -/





end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSectionNinePostHeightLocalInputConnector -/
section


/-!
# Paper-faithful finite inputs after the Section 8 height choice

The legacy symmetric-height input fixes a bridge whose baseline has mass
`q0`.  After the integer height `d` is chosen, the paper instead installs a
fresh barycentric target of mass

`qn = q0 - d`.

This file keeps those two stages separate.  A scaffold bridge contributes
only the structured sample needed to define the rounded frozen-top source.
The certificate-dependent logarithmic target is the literal
`log certificate.prechargedTailTarget`; its rounded frozen ledger determines
`A0`.  From the resulting post-height target `Tpost` we construct a new
active-mass bridge `Bpost`, whose baseline is definitionally the scaled
post-height seed and whose partition is the canonical mesh partition.

The source and dependent structures below are finite input packages, not
new analytic assertions.  The source package is discharged by the existing
post-height source-prebridge theorem.  The dependent package lists exactly
the remaining hypotheses consumed by the audited arbitrary-source Post-hfit
producer.  The final adapter packages the result as the public top-frozen
synchronized input for this same `Bpost`, realization, and certificate.
-/

open Set
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.PaperHeadSimplex
open Erdos390.Full.RegularMeshPrimeCutoffs
open Erdos390.Full.RegularRelativeMesh

noncomputable section

namespace BankPaperRealization

/-! ## Certificate-dependent post-height scalars -/











/-! ## The fresh post-height bridge -/



namespace BankPaperCanonicalSectionNinePostHeightBridgeInputsAt

variable
    {delta eta : Real} {M : RegularRelativeMesh.Mesh delta eta}
    {P : Finset Nat}
    {Bsource : BridgeData (PaperHeadSimplex.Tag P)
      (BankPaperCanonicalExponentBand M)}
    {c : Real} {depth K0 : Nat}
    {R : BankPaperRealization Bsource.sampleData.n
      (upperEndpoint Bsource.sampleData.n
        (upperTailLength c Bsource.sampleData.n))}
    {certificate : GuardedCentralAnchorCertificate c depth
      Bsource.sampleData.n R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth)}
    {I : PhysicalIntervals} {deltaStar : Real} {hdelta : 0 < delta}













































end BankPaperCanonicalSectionNinePostHeightBridgeInputsAt

namespace BankPaperCanonicalSectionNinePostHeightBridgeInputsAt

variable
    {delta eta : Real} {M : RegularRelativeMesh.Mesh delta eta}
    {P : Finset Nat}
    {Bsource : BridgeData (PaperHeadSimplex.Tag P)
      (BankPaperCanonicalExponentBand M)}
    {c : Real} {depth K0 : Nat}
    {R : BankPaperRealization Bsource.sampleData.n
      (upperEndpoint Bsource.sampleData.n
        (upperTailLength c Bsource.sampleData.n))}
    {certificate : GuardedCentralAnchorCertificate c depth
      Bsource.sampleData.n R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth)}
    {I : PhysicalIntervals} {deltaStar : Real} {hdelta : 0 < delta}







end BankPaperCanonicalSectionNinePostHeightBridgeInputsAt

/-! ## Literal source and finite geometry -/



namespace BankPaperCanonicalSectionNinePostHeightSourceInputsAt

variable
    {delta eta : Real} {M : RegularRelativeMesh.Mesh delta eta}
    {P : Finset Nat}
    {Bsource : BridgeData (PaperHeadSimplex.Tag P)
      (BankPaperCanonicalExponentBand M)}
    {c : Real} {depth K0 : Nat}
    {R : BankPaperRealization Bsource.sampleData.n
      (upperEndpoint Bsource.sampleData.n
        (upperTailLength c Bsource.sampleData.n))}
    {certificate : GuardedCentralAnchorCertificate c depth
      Bsource.sampleData.n R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth)}
    {I : PhysicalIntervals} {deltaStar : Real} {hdelta : 0 < delta}
    {J : BankPaperCanonicalSectionNinePostHeightBridgeInputsAt
      (K0 := K0) M Bsource R certificate I deltaStar hdelta}

/-- Physical geometry puts every occupied active coordinate in the complete
guarded smooth row. -/
theorem activeSmooth
    (S : BankPaperCanonicalSectionNinePostHeightSourceInputsAt
      M Bsource R certificate I deltaStar hdelta J) :
    bankPaperCanonicalStructuredActiveValues
        J.postHeightBridge.sampleData ⊆
      R.roughCanonicalGuardedRow certificate deltaStar (K0 + 1) 1 :=
  bankPaperCanonicalStructuredActiveValues_subset_guardedSmoothRow_of_physicalIntervals
    J.postHeightBridge R certificate deltaStar I S.lowerOne S.upperTwo
      J.postHeightHlo J.postHeightHhi S.roughDepth S.outsideGuard

/-- The same interval geometry places every occupied active value in the
broad lower block used by arbitrary-seed replacement. -/
theorem activeBroad
    (S : BankPaperCanonicalSectionNinePostHeightSourceInputsAt
      M Bsource R certificate I deltaStar hdelta J)
    (m : J.postHeightBridge.sampleData.Sample) :
    J.postHeightBridge.sampleData.value m ∈
      roughBroadLowerBlock J.postHeightBridge.sampleData.n
        (upperTailLength c J.postHeightBridge.sampleData.n)
        (K0 + 1) :=
  bankPaperCanonicalStructuredValue_mem_roughBroadLowerBlock_of_physicalIntervals
    J.postHeightBridge I
      (upperTailLength c J.postHeightBridge.sampleData.n)
      (K0 + 1) S.lowerOne S.upperTwo J.postHeightHlo
      J.postHeightHhi S.upperBroad m







end BankPaperCanonicalSectionNinePostHeightSourceInputsAt

/-! ## Remaining Proposition 8.7 and slack inputs -/



namespace BankPaperCanonicalSectionNinePostHeightDependentInputsAt

variable
    {delta eta : Real} {M : RegularRelativeMesh.Mesh delta eta}
    {P : Finset Nat}
    {Bsource : BridgeData (PaperHeadSimplex.Tag P)
      (BankPaperCanonicalExponentBand M)}
    {c : Real} {depth K0 : Nat}
    {R : BankPaperRealization Bsource.sampleData.n
      (upperEndpoint Bsource.sampleData.n
        (upperTailLength c Bsource.sampleData.n))}
    {certificate : GuardedCentralAnchorCertificate c depth
      Bsource.sampleData.n R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth)}
    {I : PhysicalIntervals} {deltaStar sigma Cpost : Real}
    {hdelta : 0 < delta}
    {J : BankPaperCanonicalSectionNinePostHeightBridgeInputsAt
      (K0 := K0) M Bsource R certificate I deltaStar hdelta}
    {S : BankPaperCanonicalSectionNinePostHeightSourceInputsAt
      M Bsource R certificate I deltaStar hdelta J}



















end BankPaperCanonicalSectionNinePostHeightDependentInputsAt

/-! ## Exact placement-rate transport -/



/-! ## Finite package producer and synchronized adapter -/





end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalGuardedPostchargeCorrectionRateClosure -/
section


/-!
# Paper-rate closure for the guarded postcharge correction

The raw nonsmooth correction already has the strict
`secondOrderScale / (p * L)` bound.  The implemented selector uses the same
row discrepancies after removing at most three guarded coordinates and
adding the fixed postcharge numerator shift.

The existing finite postcharge-density theorem is stronger than its usual
endpoint-slack specialization: its reserve parameter is only the requested
upper bound.  Taking that parameter to be a fixed constant divided by `L`
and using `L^2 = o(n^deltaStar)` gives a uniform guarded density
`O(1 / L^2)`.  The guarded pools are subsets of the raw pools, so the
existing global `4n/p` valuation census then gives the strict paper rate.

Finally, the guarded-minus-raw defect is bounded by the sum of the two
aggregate corrections.  This avoids imposing a separate cross-moment
estimate.
-/

open Filter Topology Asymptotics
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization



theorem roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant_pos
    (W K0 : Nat) {c beta : Real} (hc : 0 < c) :
    0 <
      roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
        W K0 c beta := by
  unfold roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
  have hC :=
    roughCanonicalSharpUnifiedRowScaleConstant_nonneg
      W K0 (beta := beta) hc
  have hG :=
    roughCanonicalBalancedGuardNumeratorConstant_pos
      W K0 (beta := beta) hc
  exact div_pos (mul_pos (by norm_num) (by positivity))
    (roughCanonicalRawBroadPoolDensity_pos W)







/-- Guarded active pools are subpools of the raw active pools, so their
total valuation obeys the same `4n/p` census. -/
theorem
    sum_activeGuardedPostchargeCorrectionPool_factorization_le_four_mul_div_prime
    {c : Real} {depth n W K : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar : Real) {p : Nat} (hp : p.Prime) :
    (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
        (upperTailLength c n) K deltaStar,
      ∑ a ∈ R.roughCanonicalGuardedBroadCorrectionPool certificate
          deltaStar W K label,
        (a.factorization p : Real)) <=
      4 * (n : Real) / (p : Real) := by
  calc
    (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
        (upperTailLength c n) K deltaStar,
      ∑ a ∈ R.roughCanonicalGuardedBroadCorrectionPool certificate
          deltaStar W K label,
        (a.factorization p : Real)) <=
      ∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
          (upperTailLength c n) K deltaStar,
        ∑ a ∈ roughCanonicalBroadCorrectionPool W n
            (upperTailLength c n) K (yNat n) label,
          (a.factorization p : Real) := by
      apply Finset.sum_le_sum
      intro label _hlabel
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (R.roughCanonicalGuardedBroadCorrectionPool_subset_broadPool
          certificate deltaStar W K label)
        (fun (a : Nat) _ha _hnew =>
          Nat.cast_nonneg (a.factorization p))
    _ <= 4 * (n : Real) / (p : Real) :=
      sum_activeRawCorrectionPool_factorization_le_four_mul_div_prime
        W n (upperTailLength c n) K deltaStar hp

/-- A uniform absolute guarded density bound and the preceding valuation
census bound the whole implemented aggregate correction. -/
theorem
    abs_roughCanonicalAggregateGuardedPostchargeRowCorrection_le_uniformDensity
    {c : Real} {depth n W K p : Nat}
    (R : BankPaperRealization n
      (upperEndpoint n (upperTailLength c n)))
    (certificate : GuardedCentralAnchorCertificate c depth n
      R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth))
    (deltaStar alpha beta ell densityBound : Real)
    (hp : p.Prime) (hdensityBound : 0 <= densityBound)
    (hdensity :
      ∀ label ∈ roughCanonicalActiveRawCorrectionLabels n
          (upperTailLength c n) K deltaStar,
        abs
          (R.roughCanonicalGuardedPostchargeCorrectionDensity certificate
            deltaStar W K label alpha beta ell) <= densityBound) :
    abs
      (R.roughCanonicalAggregateGuardedPostchargeRowCorrection certificate
        deltaStar W K alpha beta ell p) <=
      densityBound * (4 * (n : Real) / (p : Real)) := by
  unfold roughCanonicalAggregateGuardedPostchargeRowCorrection
  calc
    abs
        (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
            (upperTailLength c n) K deltaStar,
          R.roughCanonicalGuardedPostchargeCorrectionDensity certificate
              deltaStar W K label alpha beta ell *
            ∑ a ∈
                R.roughCanonicalGuardedBroadCorrectionPool certificate
                  deltaStar W K label,
              (a.factorization p : Real)) <=
      ∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
          (upperTailLength c n) K deltaStar,
        abs
          (R.roughCanonicalGuardedPostchargeCorrectionDensity certificate
            deltaStar W K label alpha beta ell) *
          (∑ a ∈
              R.roughCanonicalGuardedBroadCorrectionPool certificate
                deltaStar W K label,
            (a.factorization p : Real)) := by
      calc
        abs (∑ label ∈ _, _ * _) <=
            ∑ label ∈ _, abs (_ * _) :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro label _hlabel
          rw [abs_mul, abs_of_nonneg (by positivity :
            0 <=
              ∑ a ∈
                R.roughCanonicalGuardedBroadCorrectionPool certificate
                  deltaStar W K label,
                (a.factorization p : Real))]
    _ <=
      ∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
          (upperTailLength c n) K deltaStar,
        densityBound *
          (∑ a ∈
              R.roughCanonicalGuardedBroadCorrectionPool certificate
                deltaStar W K label,
            (a.factorization p : Real)) := by
      apply Finset.sum_le_sum
      intro label hlabel
      exact mul_le_mul_of_nonneg_right (hdensity label hlabel) (by positivity)
    _ = densityBound *
        (∑ label ∈ roughCanonicalActiveRawCorrectionLabels n
            (upperTailLength c n) K deltaStar,
          ∑ a ∈
              R.roughCanonicalGuardedBroadCorrectionPool certificate
                deltaStar W K label,
            (a.factorization p : Real)) := by
      rw [Finset.mul_sum]
    _ <= densityBound * (4 * (n : Real) / (p : Real)) :=
      mul_le_mul_of_nonneg_left
        (R.sum_activeGuardedPostchargeCorrectionPool_factorization_le_four_mul_div_prime
          certificate deltaStar hp)
        hdensityBound

/-- The implemented guarded aggregate correction has the strict paper
rate, uniformly in the realization, certificate, and prime. -/
theorem
    eventually_abs_roughCanonicalAggregateGuardedPostchargeRowCorrection_le_strictScale
    (W K0 : Nat) {c beta deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar) :
    ∀ᶠ n : Nat in atTop,
      forall (depth : Nat)
        (R : BankPaperRealization n
          (upperEndpoint n (upperTailLength c n)))
        (certificate : GuardedCentralAnchorCertificate c depth n
          R.anchorGuardLeftCore R.anchorGuardRightCore
          (R.centralChangedMarkers depth)),
      centralAnchorCutoffThreshold depth <= n ->
      yNat n < centralAnchorCutoff depth n ->
      forall p : Nat, p.Prime ->
        abs
          (R.roughCanonicalAggregateGuardedPostchargeRowCorrection
            certificate deltaStar W (K0 + 1)
            (roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n))
            beta (L n) p) <=
          roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
              W K0 c beta *
            secondOrderScale n / ((p : Real) * L n) := by
  have hdensity :=
    eventually_roughCanonicalUniformGuardedPostchargeCorrectionDensityBound
      W K0 (beta := beta) hc hdelta
  let D :=
    roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
      W K0 c beta
  have hD : 0 <= D := by
    exact
      (roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant_pos
        W K0 (beta := beta) hc).le
  filter_upwards [eventually_gt_atTop 1, hdensity]
      with n hn hdensityN
  intro depth R certificate hnCutoff hyCutoff p hp
  have hbound :=
    R.abs_roughCanonicalAggregateGuardedPostchargeRowCorrection_le_uniformDensity
      (W := W) (K := K0 + 1) (p := p)
      certificate deltaStar
      (roughHeadBalancedAlpha W n (upperTailLength c n)
        (K0 + 1) beta (L n))
      beta (L n) (D / (4 * L n ^ 2)) hp
      (div_nonneg hD
        (mul_nonneg (by norm_num) (sq_nonneg (L n))))
      (hdensityN depth R certificate hnCutoff hyCutoff)
  have hpReal : (0 : Real) < (p : Real) := by
    exact_mod_cast hp.pos
  have hL : 0 < L n := L_pos hn
  calc
    abs
        (R.roughCanonicalAggregateGuardedPostchargeRowCorrection
          certificate deltaStar W (K0 + 1)
          (roughHeadBalancedAlpha W n (upperTailLength c n)
            (K0 + 1) beta (L n))
          beta (L n) p) <=
      (D / (4 * L n ^ 2)) *
        (4 * (n : Real) / (p : Real)) := hbound
    _ = D * secondOrderScale n / ((p : Real) * L n) := by
      unfold secondOrderScale Erdos390.Full.Scale.L
      field_simp [hpReal.ne', hL.ne']

/-- Consequently the literal guarded-minus-raw correction defect has the
strict paper rate.  No cross-moment premise remains. -/
theorem
    eventually_abs_roughCanonicalAggregateGuardedRawCorrectionValuationDefect_le_strictScale
    (W K0 : Nat) {c beta deltaStar : Real}
    (hc : 0 < c) (hdelta : 0 < deltaStar) :
    ∀ᶠ n : Nat in atTop,
      forall (depth : Nat)
        (R : BankPaperRealization n
          (upperEndpoint n (upperTailLength c n)))
        (certificate : GuardedCentralAnchorCertificate c depth n
          R.anchorGuardLeftCore R.anchorGuardRightCore
          (R.centralChangedMarkers depth)),
      centralAnchorCutoffThreshold depth <= n ->
      yNat n < centralAnchorCutoff depth n ->
      forall p : Nat, p.Prime ->
        abs
          (R.roughCanonicalAggregateGuardedRawCorrectionValuationDefect
            certificate deltaStar W (K0 + 1)
            (roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n))
            beta (L n) p) <=
          (roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
              W K0 c beta +
            roughCanonicalUniformRawRowCorrectionDensityConstant
              W K0 c beta) *
            secondOrderScale n / ((p : Real) * L n) := by
  have hguarded :=
    eventually_abs_roughCanonicalAggregateGuardedPostchargeRowCorrection_le_strictScale
      W K0 (beta := beta) hc hdelta
  have hraw :=
    eventually_roughCanonicalAggregateRawRowCorrectionBound_strictScale
      W K0 (beta := beta) hc hdelta
  filter_upwards [hguarded, hraw] with n hguardedN hrawN
  intro depth R certificate hnCutoff hyCutoff p hp
  have hguardedBound :=
    hguardedN depth R certificate hnCutoff hyCutoff p hp
  have hrawBound := hrawN p hp
  unfold RoughCanonicalAggregateRawRowCorrectionBound at hrawBound
  unfold roughCanonicalAggregateGuardedRawCorrectionValuationDefect
  calc
    abs
        (R.roughCanonicalAggregateGuardedPostchargeRowCorrection
            certificate deltaStar W (K0 + 1)
            (roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n))
            beta (L n) p -
          roughCanonicalAggregateRawRowCorrection W n
            (upperTailLength c n) (K0 + 1) deltaStar
            (roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n))
            beta (L n) p) <=
      abs
          (R.roughCanonicalAggregateGuardedPostchargeRowCorrection
            certificate deltaStar W (K0 + 1)
            (roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n))
            beta (L n) p) +
        abs
          (roughCanonicalAggregateRawRowCorrection W n
            (upperTailLength c n) (K0 + 1) deltaStar
            (roughHeadBalancedAlpha W n (upperTailLength c n)
              (K0 + 1) beta (L n))
            beta (L n) p) :=
      abs_sub _ _
    _ <=
      roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
            W K0 c beta *
          secondOrderScale n / ((p : Real) * L n) +
        roughCanonicalUniformRawRowCorrectionDensityConstant W K0 c beta *
          secondOrderScale n / ((p : Real) * L n) :=
      add_le_add hguardedBound hrawBound
    _ =
      (roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
            W K0 c beta +
          roughCanonicalUniformRawRowCorrectionDensityConstant W K0 c beta) *
        secondOrderScale n / ((p : Real) * L n) := by ring

end BankPaperRealization

end

end Erdos390.WholePaper

end

/- Source module: Erdos390.WholePaper.BankPaperCanonicalSectionNinePostHeightPlacedSelectorDeficitRateConnector -/
section


/-!
# Uniform paper rate for the placed post-height selector deficit

The eventual ordinary-log connector proves the required pointwise
`B.q / (p * B.L)` estimate only as a local intermediate assertion.  This
file exports that intermediate conclusion for the literal fresh post-height
bridge and its literal placed selector.

No implementation-rate package is assumed.  Its three entries are
constructed from:

* the uniform rounded smooth source-to-guarded valuation defect;
* the eventual aggregate guarded-minus-raw correction defect;
* the uniform Section 9 post-height placement valuation moment.

The balanced complete residual is closed by the same raw, exceptional,
raw-row, and guard chain as in the ordinary-log connector.  Finally the
lower comparison

`cMass * secondOrderScale n <= J.postHeightBridge.q`

converts the natural second-order scale to the exact normalization required
by
`BankPaperCanonicalSectionNinePostHeightDependentInputsAt.selectorDeficit`.
-/

open Filter Topology Set
open scoped BigOperators

namespace Erdos390.WholePaper

open Erdos390.Full
open Erdos390.Full.ArithmeticModel
open Erdos390.Full.ArithmeticBandGeometry
open Erdos390.Full.HeadPattern
open Erdos390.Full.FiniteProbability
open Erdos390.Full.PaperBridgeFit
open Erdos390.Full.PaperGuardCensus
open Erdos390.Full.PaperHeadSimplex
open Erdos390.Full.RegularMeshPrimeCutoffs
open Erdos390.Full.RegularRelativeMesh
open Erdos390.Full.Scale

noncomputable section

namespace BankPaperRealization

set_option maxHeartbeats 2400000

/-- The literal placed selector on the fresh post-height bridge eventually
has the exact pointwise deficit rate consumed by
`BankPaperCanonicalSectionNinePostHeightDependentInputsAt`.

The constant is fixed before `n`, the mesh, the bridge, the realization,
the certificate, and the medium prime.  The hypotheses left explicit are
the primitive canonical-family synchronizations and analytic estimates
which are not fields of the finite `J`/`S` packages.  In particular, no
three-term implementation package is an input. -/
theorem
    exists_eventually_bankPaperCanonicalSectionNinePostHeightPlacedSelector_deficit_paperRate
    (Phead : Finset Nat)
    (Patterns : PaperHeadSimplex.Tag Phead → Pattern)
    (I : PhysicalIntervals)
    (Cprom Cbank : Nat) (G : ∀ n, Ledger n Cprom Cbank)
    (W K0 depth : Nat)
    (hTwoW : 2 ≤ W)
    (hHeadLe : ∀ h, ∀ q ∈ (Patterns h).primes, q ≤ W)
    {c deltaStar betaProt betaAct epsilon cMass Azero Cd : Real}
    (hc : 0 < c)
    (hdelta : 0 < deltaStar)
    (hdeltaUpper : deltaStar < 1 / 18)
    (hepsilon : 0 < epsilon)
    (hcMass : 0 < cMass)
    (hAzero : 0 ≤ Azero)
    (hCd : 0 ≤ Cd)
    (hprefix : 2 * depth + 1 ≤ W) :
    ∃ Cinitial : Real, 0 ≤ Cinitial ∧
      ∀ᶠ n : Nat in atTop,
        ∀ {delta eta : Real}
          (M : RegularRelativeMesh.Mesh delta eta)
          (hmesh : 0 < delta)
          (Bsource : BridgeData (PaperHeadSimplex.Tag Phead)
            (BankPaperCanonicalExponentBand M)),
        Bsource.sampleData.n = n →
        Bsource.sampleData.W = W →
        ∀
          (R : BankPaperRealization Bsource.sampleData.n
            (upperEndpoint Bsource.sampleData.n
              (upperTailLength c Bsource.sampleData.n)))
          (certificate : GuardedCentralAnchorCertificate c depth
            Bsource.sampleData.n R.anchorGuardLeftCore
            R.anchorGuardRightCore (R.centralChangedMarkers depth))
          (J : BankPaperCanonicalSectionNinePostHeightBridgeInputsAt
            (K0 := K0) M Bsource R certificate I deltaStar hmesh)
          (_S : BankPaperCanonicalSectionNinePostHeightSourceInputsAt
            M Bsource R certificate I deltaStar hmesh J),
        J.betaProt = betaProt →
        J.betaAct = betaAct →
        ∀
          (hsep :
            physicalBound (I.upper .minus)
                J.postHeightBridge.sampleData.n <
              physicalBound (I.lower .plus)
                J.postHeightBridge.sampleData.n)
          (hremaining :
            ∀ cell : Cell (PaperHeadSimplex.Tag Phead),
              (rawCell Patterns I J.postHeightBridge.sampleData.n cell \
                (G J.postHeightBridge.sampleData.n).guards).Nonempty),
        J.postHeightBridge.sampleData =
            canonicalSampleData
              (W := J.postHeightBridge.sampleData.W)
              Patterns I (G J.postHeightBridge.sampleData.n)
                hsep hremaining →
        J.qTilde =
            bankPaperCanonicalGuardedSmoothBaseMass R certificate
              deltaStar J.postHeightBridge.sampleData.W
                (K0 + 1) J.betaAct →
        (0 ≤ J.alpha ∧ J.alpha ≤ 1) →
        (0 ≤ J.beta / J.postHeightBridge.L ∧
          J.beta / J.postHeightBridge.L ≤ 1) →
        (R.roughCanonicalGuardedBroadCorrectionPool certificate
          deltaStar J.postHeightBridge.sampleData.W
            (K0 + 1) 1).Nonempty →
        |(J.d : Real)| ≤
          Cd *
            (secondOrderScale J.postHeightBridge.sampleData.n /
              J.postHeightBridge.L) →
        cMass * secondOrderScale J.postHeightBridge.sampleData.n ≤
          J.postHeightBridge.q →
        (∀ p : BandPrime J.postHeightBridge.sampleData.n
              J.postHeightBridge.sampleData.W,
          ∀ sigma : PhysicalSign,
            (J.postHeightBridge.guardedCellProbability
                (none, sigma)).expect
                (fun m ↦ valuation p.1 (m : Nat)) ≤
              Azero / (p.1 : Real)) →
        ∀ p ∈ primeBand J.postHeightBridge.sampleData.n
            J.postHeightBridge.sampleData.W,
          abs
              (bankPaperCanonicalSelectorValuationDeficit
                R certificate
                (R.paperFixedExceptionalFactors deltaStar)
                (R.roughCanonicalGuardedCandidateSet certificate
                  deltaStar (K0 + 1))
                J.placedPreSelector p) ≤
            Cinitial * J.postHeightBridge.q /
              ((p : Real) * J.postHeightBridge.L) := by
  have hW : 1 < W := by omega
  have hdeltaOne : deltaStar ≤ 1 := by
    exact hdeltaUpper.le.trans (by norm_num)
  obtain ⟨Csource, hCsource, Nsource, hsource⟩ :=
    exists_uniform_topFrozenRoundedSmoothSourceToGuardedValuationDefectBound_paperRate
      Phead Patterns I Cprom Cbank G W K0 depth hW hHeadLe hc
        betaAct Azero hAzero
  obtain ⟨Cplacement, hCplacement, Nplacement, hplacement⟩ :=
    exists_uniform_sectionNinePostHeightPlacementValuationMoment_paperRate
      Phead Patterns I Cprom Cbank G W K0 depth hW hHeadLe hc
        betaAct Azero Cd hAzero hCd
  let Craw : Real :=
    roughCanonicalBalancedRawSignedValuationConstant
      W K0 c (betaProt + betaAct)
  let Crow : Real :=
    roughCanonicalUniformRawRowCorrectionDensityConstant
      W K0 c (betaProt + betaAct)
  let CguardedRaw : Real :=
    roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant
        W K0 c (betaProt + betaAct) +
      Crow
  have hCraw : 0 ≤ Craw := by
    exact
      roughCanonicalBalancedRawSignedValuationConstant_nonneg
        W K0 hc
  have hCrow : 0 ≤ Crow := by
    exact
      roughCanonicalUniformRawRowCorrectionDensityConstant_nonneg
        W K0 hc
  have hCguardedRaw : 0 ≤ CguardedRaw := by
    dsimp only [CguardedRaw]
    exact
      add_nonneg
        (roughCanonicalUniformGuardedPostchargeCorrectionDensityConstant_pos
          W K0 (beta := betaProt + betaAct) hc).le
        hCrow
  have hraw :=
    eventually_roughCanonicalBalancedRawSignedValuationResidualBound
      W K0 (beta := betaProt + betaAct) hc
  obtain ⟨Cexceptional, hCexceptional, hcomplete⟩ :=
    exists_eventually_roughCanonicalBalancedCompleteSignedResidualBound_of_raw
      W K0 depth
      (c := c) (deltaStar := deltaStar)
      (beta := betaProt + betaAct) (Craw := Craw)
      (epsilon := epsilon)
      hc hdelta hdeltaUpper hepsilon hTwoW hprefix
  have hguardedRaw :=
    eventually_abs_roughCanonicalAggregateGuardedRawCorrectionValuationDefect_le_strictScale
      W K0 (c := c) (beta := betaProt + betaAct)
        (deltaStar := deltaStar) hc hdelta
  have hyCutoff :=
    eventually_yNat_lt_centralAnchorCutoff depth
  let Ccomplete : Real := Craw + Cexceptional + Crow + epsilon
  let Ctotal : Real :=
    Ccomplete + Csource + CguardedRaw + Cplacement
  let Cinitial : Real := Ctotal / cMass
  have hCcomplete : 0 ≤ Ccomplete := by
    dsimp only [Ccomplete]
    exact
      add_nonneg
        (add_nonneg (add_nonneg hCraw hCexceptional) hCrow)
        hepsilon.le
  have hCtotal : 0 ≤ Ctotal := by
    dsimp only [Ctotal]
    exact
      add_nonneg
        (add_nonneg
          (add_nonneg hCcomplete hCsource.le)
          hCguardedRaw)
        hCplacement.le
  have hCinitial : 0 ≤ Cinitial :=
    div_nonneg hCtotal hcMass.le
  refine ⟨Cinitial, hCinitial, ?_⟩
  filter_upwards [
      eventually_ge_atTop Nsource,
      eventually_ge_atTop Nplacement,
      eventually_ge_atTop (centralAnchorCutoffThreshold depth),
      hyCutoff, hguardedRaw, hraw, hcomplete]
      with n hNsource hNplacement hnCutoff hyCutoffN
        hguardedRawN hrawN hcompleteN
  intro delta eta M hmesh Bsource hBn hBW R certificate J _S
    hbetaProt hbetaAct hsep hremaining hcanonical hmassSync
    halpha hbeta hpool hd hmassLower hzeroMean p hpBand
  subst n
  subst W
  cases hbetaProt
  cases hbetaAct
  have hp : p.Prime := prime_of_mem_primeBand hpBand
  have hWp : Bsource.sampleData.W < p :=
    cutoff_lt_of_mem_primeBand hpBand
  have hpY : p ≤ yNat Bsource.sampleData.n :=
    le_yNat_of_mem_primeBand hpBand
  let pBand :
      BandPrime J.postHeightBridge.sampleData.n
        J.postHeightBridge.sampleData.W :=
    ⟨p, hpBand⟩
  let scale : Real :=
    secondOrderScale J.postHeightBridge.sampleData.n /
      ((p : Real) * J.postHeightBridge.L)
  have hvalues :
      ∀ m : J.postHeightBridge.sampleData.Sample,
        J.postHeightBridge.sampleData.value m ∈
          R.roughCanonicalGuardedRow certificate deltaStar
            (K0 + 1) 1 := by
    intro m
    exact
      _S.activeSmooth
        (mem_bankPaperCanonicalStructuredActiveValues.mpr ⟨m, rfl⟩)
  have hsourceP :=
    hsource J.postHeightBridge R certificate J.Tsource
      deltaStar J.betaProt J.qTilde hNsource rfl
      hsep hremaining hcanonical hmassSync hdeltaOne
      hvalues hpool pBand (hzeroMean pBand)
  have hplacementP :=
    hplacement J.postHeightBridge R certificate J.Tsource
      J.postHeightHlo J.postHeightHhi J.postHeightTargetInputs
      deltaStar J.betaProt J.qTilde hNplacement rfl
      hsep hremaining hcanonical hmassSync hdeltaOne
      hvalues _S.activeBroad hpool J.roundedQ0_eq_postHeightBridge
      hd pBand (hzeroMean pBand)
  have hguardedRawP :
      abs
          (R.roughCanonicalAggregateGuardedRawCorrectionValuationDefect
            certificate deltaStar J.postHeightBridge.sampleData.W
              (K0 + 1)
              (bankPaperCanonicalPostHfitBalancedAlpha
                J.postHeightBridge c K0 J.betaProt J.betaAct)
              (J.betaProt + J.betaAct)
              J.postHeightBridge.L p) ≤
        CguardedRaw * scale := by
    have hbound :=
      hguardedRawN depth R certificate hnCutoff hyCutoffN p hp
    simpa only [
      CguardedRaw, Crow, scale,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.postHeightBridge_sampleData,
      bankPaperCanonicalPostHfitBalancedAlpha,
      BridgeData.L, mul_div_assoc] using hbound
  have himplementation :
      BankPaperCanonicalTopFrozenRoundedMediumPrimeImplementationRateInputs
        J.postHeightBridge K0 R certificate J.Tsource deltaStar
          J.betaProt J.betaAct J.qTilde J.postHeightActiveSeed
          p scale Csource CguardedRaw Cplacement :=
    bankPaperCanonicalTopFrozenRoundedMediumPrimeImplementationRateInputs_of_smooth_aggregateGuardedRaw_and_placement
      J.postHeightBridge K0 R certificate J.Tsource deltaStar
        J.betaProt J.betaAct J.qTilde J.postHeightActiveSeed
        p scale Csource CguardedRaw Cplacement
        hsourceP hguardedRawP hplacementP
  have hrawP := hrawN p hp hWp hpY
  have hcompleteP :=
    hcompleteN R R.anchorGuardLeftCore R.anchorGuardRightCore
      (R.centralChangedMarkers depth) certificate p
      (by
        simpa only [
          BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.alpha,
          bankPaperCanonicalPostHfitBalancedAlpha,
          BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.postHeightBridge_sampleData,
          BridgeData.L] using halpha)
      (by
        simpa only [
          BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.beta,
          BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.postHeightBridge_sampleData,
          BridgeData.L] using hbeta)
      hp hWp hpY hrawP
  have hcompleteScale :
      abs
          (R.roughCanonicalBalancedCompleteSignedResidual
            J.postHeightBridge.sampleData.W K0 certificate
              deltaStar (J.betaProt + J.betaAct) p) ≤
        Ccomplete * scale := by
    simpa only [
      Ccomplete, Craw, Crow, scale,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.postHeightBridge_sampleData,
      BridgeData.L, mul_div_assoc] using hcompleteP
  have htarget :
      BankPaperCanonicalSignedResidualTargetLedger
        R certificate deltaStar p :=
    bankPaperCanonicalSignedResidualTargetLedger_of_chargeDvd
      (W := J.postHeightBridge.sampleData.W)
      R certificate deltaStar hprefix hp hWp _S.charge_dvd
  have hselector :=
    abs_bankPaperCanonicalTopFrozenRoundedPostHfitStructuredPreSelector_deficit_le_scale_of_balancedComplete_and_implementation
      J.postHeightBridge K0 R certificate J.Tsource deltaStar
        J.betaProt J.betaAct J.qTilde J.postHeightActiveSeed
        p scale Ccomplete Csource CguardedRaw Cplacement
        _S.activeSmooth htarget hcompleteScale himplementation
  have hselectorScale :
      abs
          (bankPaperCanonicalSelectorValuationDeficit
            R certificate (R.paperFixedExceptionalFactors deltaStar)
            (R.roughCanonicalGuardedCandidateSet certificate
              deltaStar (K0 + 1))
            J.placedPreSelector p) ≤
        Ctotal * scale := by
    simpa only [
      Ctotal,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.alpha,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.beta,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.placedPreSelector,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.postHeightActiveSeed,
      BankPaperCanonicalSectionNinePostHeightBridgeInputsAt.postHeightBridge_sampleData,
      bankPaperCanonicalSectionNinePostHeightPlacedPreSelector,
      bankPaperCanonicalPostHfitBalancedAlpha,
      BridgeData.L] using
      hselector
  have hsecond :
      secondOrderScale J.postHeightBridge.sampleData.n ≤
        J.postHeightBridge.q / cMass := by
    apply (le_div_iff₀ hcMass).2
    simpa only [mul_comm] using hmassLower
  have hnum :
      Ctotal * secondOrderScale J.postHeightBridge.sampleData.n ≤
        Cinitial * J.postHeightBridge.q := by
    calc
      Ctotal * secondOrderScale J.postHeightBridge.sampleData.n ≤
          Ctotal * (J.postHeightBridge.q / cMass) :=
        mul_le_mul_of_nonneg_left hsecond hCtotal
      _ = Cinitial * J.postHeightBridge.q := by
        dsimp only [Cinitial]
        ring
  have hpReal : (0 : Real) < p := by
    exact_mod_cast hp.pos
  have hdenom :
      0 ≤ (p : Real) * J.postHeightBridge.L :=
    mul_nonneg hpReal.le J.postHeightBridge.L_pos.le
  have hscaleToMass :
      Ctotal * scale ≤
        Cinitial * J.postHeightBridge.q /
          ((p : Real) * J.postHeightBridge.L) := by
    dsimp only [scale]
    calc
      Ctotal *
          (secondOrderScale J.postHeightBridge.sampleData.n /
            ((p : Real) * J.postHeightBridge.L)) =
          (Ctotal *
            secondOrderScale J.postHeightBridge.sampleData.n) /
              ((p : Real) * J.postHeightBridge.L) := by ring
      _ ≤
          (Cinitial * J.postHeightBridge.q) /
            ((p : Real) * J.postHeightBridge.L) :=
        div_le_div_of_nonneg_right hnum hdenom
  exact hselectorScale.trans hscaleToMass

end BankPaperRealization

end

end Erdos390.WholePaper

end

theorem solution : Erdos390.RemainingAnalyticGoal007_002 := by
  exact @Erdos390.WholePaper.BankPaperRealization.exists_eventually_bankPaperCanonicalSectionNinePostHeightPlacedSelector_deficit_paperRate
