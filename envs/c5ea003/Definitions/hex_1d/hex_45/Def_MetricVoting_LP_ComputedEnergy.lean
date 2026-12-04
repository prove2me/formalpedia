-- Prove2me | Definitions.hex_1d.hex_45.Def_MetricVoting_LP_ComputedEnergy
-- name    : MetricVoting_LP_ComputedEnergy
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:48:24.996613+00:00
-- url     : https://prove2.me/theorems/1d4508d4-b012-552e-a6cb-70000e143164
-- title:
--   Exact LP-computed Gibbs energies
-- statement:
--   This module closes the constructive gap between the exact rational metric
--   programs and the certified rational Gibbs approximation.  For each ordered
--   list, the executable table below returns `none` precisely when either a
--   zero-optimum obstruction is feasible or a positive-optimum program is
--   unbounded.  Otherwise it takes the maximum rational optimum returned by the
--   positive programs and applies the identity `lambda = (rho - 1) / 2`.

import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Definitions.hex_7b.hex_aa.Def_MetricVoting_Computation_GibbsRangeApproximation
import Definitions.hex_fe.hex_68.Def_MetricVoting_LP_PropC1

/-!
# Exact LP-computed Gibbs energies

This module closes the constructive gap between the exact rational metric
programs and the certified rational Gibbs approximation.  For each ordered
list, the executable table below returns `none` precisely when either a
zero-optimum obstruction is feasible or a positive-optimum program is
unbounded.  Otherwise it takes the maximum rational optimum returned by the
positive programs and applies the identity `lambda = (rho - 1) / 2`.
-/

set_option autoImplicit false

namespace MetricVoting.LP.ComputedEnergy

open scoped BigOperators ENNReal
open MetricEncoding Optimization

noncomputable section

universe u v

variable {V : Type u} {C : Type v}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

/-- The finite value carried by a positive-program solver result.  The two
non-optimal constructors are assigned zero; unboundedness is detected
separately, while infeasible programs do not contribute to the maximum. -/
def positiveResultValue : Optimization.Result → ℚ
  | .infeasible => 0
  | .unbounded => 0
  | .optimal q => q

/-- Exact maximum of the finite rational values returned by the `LP_o`
solvers for one list. -/
def positiveMaximum {K : ℕ} (σ : Profile V C) (L : KList K C) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun o : C ↦
    positiveResultValue
      (Optimization.solve (positiveSystem σ o)
        (listObjectiveCoeff (V := V) L))

/-- Executable detection of a zero-optimum obstruction. -/
def hasZeroObstruction (σ : Profile V C) {K : ℕ} (L : KList K C) : Bool :=
  by
    classical
    exact decide (∃ o : C, (zeroSystem σ o L).decideFeasible = true)

/-- Executable detection of an unbounded positive-optimum program. -/
def hasUnboundedPositive (σ : Profile V C) {K : ℕ} (L : KList K C) : Bool :=
  by
    classical
    exact decide (∃ o : C,
      Optimization.solve (positiveSystem σ o)
        (listObjectiveCoeff (V := V) L) = .unbounded)

/-- The exact extended rational Gibbs energy computed by the LP/ZLP family.
`none` represents `+∞`; a finite value is the rational number
`(rho - 1) / 2`. -/
def listEnergy (σ : Profile V C) {K : ℕ} (L : KList K C) :
    Computation.RationalExtendedEnergy :=
  if hasZeroObstruction σ L || hasUnboundedPositive σ L then
    none
  else
    some ((positiveMaximum σ L - 1) / 2)

/-- Interpret an extended rational energy as the public `ENNReal` energy. -/
def toENNReal : Computation.RationalExtendedEnergy → ENNReal
  | none => ⊤
  | some q => ENNReal.ofReal (q : ℝ)

theorem hasZeroObstruction_eq_true_iff {K : ℕ} (hK : 0 < K)
    (σ : Profile V C) (L : KList K C) :
    hasZeroObstruction σ L = true ↔
      LP.HasZeroObstruction (σ := σ) (L.toLottery hK) := by
  classical
  simp only [hasZeroObstruction, decide_eq_true_eq]
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨o, (PropC1.zeroSystem_decideFeasible_iff hK σ o L).1 ho⟩
  · rintro ⟨o, d, hd⟩
    exact ⟨o, (PropC1.zeroSystem_decideFeasible_iff hK σ o L).2 ⟨d, hd⟩⟩

omit [Nonempty V] [Nonempty C] in
theorem hasUnboundedPositive_eq_true_iff {K : ℕ}
    (σ : Profile V C) (L : KList K C) :
    hasUnboundedPositive σ L = true ↔
      ∃ o : C, Optimization.solve (positiveSystem σ o)
        (listObjectiveCoeff (V := V) L) = .unbounded := by
  classical
  simp [hasUnboundedPositive]

/-- If the exact solver does not report unboundedness, its rational result
is exactly the semantic value of the corresponding positive program. -/
theorem positiveProgramValue_eq_ofReal_resultValue {K : ℕ} (hK : 0 < K)
    (σ : Profile V C) (L : KList K C) (o : C)
    (hbounded : Optimization.solve (positiveSystem σ o)
      (listObjectiveCoeff (V := V) L) ≠ .unbounded) :
    LP.positiveProgramValue (σ := σ) (L.toLottery hK) o =
      ENNReal.ofReal ((positiveResultValue
        (Optimization.solve (positiveSystem σ o)
          (listObjectiveCoeff (V := V) L)) : ℚ) : ℝ) := by
  have hs := PropC1.positiveProgramSolve_spec hK σ o L
  cases hsolve : Optimization.solve (positiveSystem σ o)
      (listObjectiveCoeff (V := V) L) with
  | infeasible =>
      rw [hsolve] at hs
      simp only at hs
      simp only [positiveResultValue, Rat.cast_zero, ENNReal.ofReal_zero]
      apply le_antisymm
      · unfold LP.positiveProgramValue
        refine iSup_le fun x ↦ ?_
        exact (hs ⟨x.1, x.2⟩).elim
      · exact bot_le
  | unbounded =>
      exact (hbounded hsolve).elim
  | optimal q =>
      rw [hsolve] at hs
      simp only at hs
      rcases hs with ⟨⟨d, hd, hvalue⟩, hupper⟩
      simp only [positiveResultValue]
      apply le_antisymm
      · unfold LP.positiveProgramValue
        refine iSup_le fun x ↦ ?_
        exact ENNReal.ofReal_le_ofReal (hupper x.1 x.2)
      · unfold LP.positiveProgramValue
        have hlower := le_iSup
          (fun x : {x : DistancePoint σ // LP.PositiveFeasible o x} ↦
            ENNReal.ofReal
              (lotterySocialCost x.1.toConsistentPseudoMetric
                (L.toLottery hK)))
          (⟨d, hd⟩ : {x : DistancePoint σ // LP.PositiveFeasible o x})
        simpa [hvalue] using hlower

/-- When neither kind of infinite obstruction is reported, the finite family
of exact solver outputs has semantic value equal to its rational maximum. -/
theorem finiteMetricProgramValue_eq_ofReal_positiveMaximum {K : ℕ}
    (hK : 0 < K) (σ : Profile V C) (L : KList K C)
    (hzero : hasZeroObstruction σ L = false)
    (hunbounded : hasUnboundedPositive σ L = false) :
    LP.finiteMetricProgramValue (σ := σ) (L.toLottery hK) =
      ENNReal.ofReal ((positiveMaximum σ L : ℚ) : ℝ) := by
  classical
  have hnozero : ¬ LP.HasZeroObstruction (σ := σ) (L.toLottery hK) := by
    intro h
    have ht := (hasZeroObstruction_eq_true_iff hK σ L).2 h
    simp [hzero] at ht
  have hnounbounded : ∀ o : C,
      Optimization.solve (positiveSystem σ o)
        (listObjectiveCoeff (V := V) L) ≠ .unbounded := by
    intro o ho
    have ht := (hasUnboundedPositive_eq_true_iff σ L).2 ⟨o, ho⟩
    simp [hunbounded] at ht
  rw [LP.finiteMetricProgramValue, if_neg hnozero]
  apply le_antisymm
  · refine iSup_le fun o ↦ ?_
    rw [positiveProgramValue_eq_ofReal_resultValue hK σ L o
      (hnounbounded o)]
    apply ENNReal.ofReal_le_ofReal
    have hq := Finset.le_sup'
      (fun c : C ↦ positiveResultValue
        (Optimization.solve (positiveSystem σ c)
          (listObjectiveCoeff (V := V) L)))
      (Finset.mem_univ o)
    change ((positiveResultValue
      (Optimization.solve (positiveSystem σ o)
        (listObjectiveCoeff (V := V) L)) : ℚ) : ℝ) ≤
          ((positiveMaximum σ L : ℚ) : ℝ)
    exact_mod_cast (by simpa [positiveMaximum] using hq)
  · obtain ⟨o, _ho, hmax⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset C)) Finset.univ_nonempty
      (fun c : C ↦ positiveResultValue
        (Optimization.solve (positiveSystem σ c)
          (listObjectiveCoeff (V := V) L)))
    calc
      ENNReal.ofReal ((positiveMaximum σ L : ℚ) : ℝ) =
          ENNReal.ofReal (((positiveResultValue
            (Optimization.solve (positiveSystem σ o)
              (listObjectiveCoeff (V := V) L))) : ℚ) : ℝ) := by
        rw [positiveMaximum, hmax]
      _ = LP.positiveProgramValue (σ := σ) (L.toLottery hK) o :=
        (positiveProgramValue_eq_ofReal_resultValue hK σ L o
          (hnounbounded o)).symm
      _ ≤ ⨆ c : C,
          LP.positiveProgramValue (σ := σ) (L.toLottery hK) c :=
        le_iSup (fun c : C ↦
          LP.positiveProgramValue (σ := σ) (L.toLottery hK) c) o

/-- An unbounded solver branch makes the corresponding semantic positive
program unbounded in `ENNReal`. -/
theorem positiveProgramValue_eq_top_of_solve_unbounded {K : ℕ}
    (hK : 0 < K) (σ : Profile V C) (L : KList K C) (o : C)
    (hunbounded : Optimization.solve (positiveSystem σ o)
      (listObjectiveCoeff (V := V) L) = .unbounded) :
    LP.positiveProgramValue (σ := σ) (L.toLottery hK) o = ⊤ := by
  have hs := PropC1.positiveProgramSolve_spec hK σ o L
  rw [hunbounded] at hs
  simp only at hs
  unfold LP.positiveProgramValue
  apply iSup_eq_top.2
  intro b hb
  obtain ⟨n, hbn⟩ := ENNReal.exists_nat_gt (ne_of_lt hb)
  obtain ⟨d, hd, hcost⟩ := hs (n : ℝ)
  refine ⟨(⟨d, hd⟩ : {d : DistancePoint σ // LP.PositiveFeasible o d}),
    hbn.trans_le ?_⟩
  have hofReal := ENNReal.ofReal_le_ofReal hcost
  simpa using hofReal

/-- Either kind of solver-detected obstruction makes the list distortion
infinite. -/
theorem profileDistortion_eq_top_of_unbounded_solve {K : ℕ}
    (hK : 0 < K) (σ : Profile V C) (L : KList K C) (o : C)
    (hunbounded : Optimization.solve (positiveSystem σ o)
      (listObjectiveCoeff (V := V) L) = .unbounded) :
    profileDistortion σ (L.toLottery hK) = ⊤ := by
  have hle := LP.positiveProgramValue_le_profileDistortion
    (σ := σ) (L.toLottery hK) o
  rw [positiveProgramValue_eq_top_of_solve_unbounded
    hK σ L o hunbounded] at hle
  exact top_unique hle

private theorem listLambda_eq_top_of_profileDistortion_eq_top {K : ℕ}
    (hK : 0 < K) (σ : Profile V C) (L : KList K C)
    (htop : profileDistortion σ (L.toLottery hK) = ⊤) :
    BiasedMetric.listLambda σ L hK = ⊤ := by
  by_contra hfinite
  have hchar := BiasedMetric.characterizationAt σ (L.toLottery hK)
  have hsumFinite :
      (1 + 2 * BiasedMetric.listLambda σ L hK : ENNReal) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hfinite⟩
  apply hsumFinite
  have hcharList : profileDistortion σ (L.toLottery hK) =
      1 + 2 * BiasedMetric.listLambda σ L hK := by
    simpa [BiasedMetric.listLambda] using hchar
  rw [← hcharList, htop]

/-- The executable rational table has exactly the public extended-real
biased-metric energy, including every infinite-energy branch. -/
theorem toENNReal_listEnergy {K : ℕ} (hK : 0 < K)
    (σ : Profile V C) (L : KList K C) :
    toENNReal (listEnergy σ L) = BiasedMetric.listLambda σ L hK := by
  classical
  cases hzero : hasZeroObstruction σ L with
  | true =>
      have hsemantic := (hasZeroObstruction_eq_true_iff hK σ L).1 hzero
      have hprofile := LP.profileDistortion_eq_top_of_zeroObstruction
        (σ := σ) (L.toLottery hK) hsemantic
      have hlambda := listLambda_eq_top_of_profileDistortion_eq_top
        hK σ L hprofile
      simp [listEnergy, hzero, toENNReal, hlambda]
  | false =>
      cases hunbounded : hasUnboundedPositive σ L with
      | true =>
          obtain ⟨o, ho⟩ :=
            (hasUnboundedPositive_eq_true_iff σ L).1 hunbounded
          have hprofile := profileDistortion_eq_top_of_unbounded_solve
            hK σ L o ho
          have hlambda := listLambda_eq_top_of_profileDistortion_eq_top
            hK σ L hprofile
          simp [listEnergy, hzero, hunbounded, toENNReal, hlambda]
      | false =>
          have hprogram := finiteMetricProgramValue_eq_ofReal_positiveMaximum
            hK σ L hzero hunbounded
          have hprofile : profileDistortion σ (L.toLottery hK) =
              ENNReal.ofReal ((positiveMaximum σ L : ℚ) : ℝ) := by
            rw [LP.profileDistortion_eq_finiteMetricProgramValue]
            exact hprogram
          have hmaxOne : (1 : ℝ) ≤ (positiveMaximum σ L : ℚ) := by
            have hone := BiasedMetric.one_le_profileDistortion
              σ (L.toLottery hK)
            rw [hprofile, ENNReal.one_le_ofReal] at hone
            exact hone
          have hchar := BiasedMetric.characterizationAt σ (L.toLottery hK)
          have hsum :
              1 + 2 * BiasedMetric.listLambda σ L hK =
                ENNReal.ofReal ((positiveMaximum σ L : ℚ) : ℝ) := by
            have hcharList : profileDistortion σ (L.toLottery hK) =
                1 + 2 * BiasedMetric.listLambda σ L hK := by
              simpa [BiasedMetric.listLambda] using hchar
            rw [← hcharList]
            exact hprofile
          have hlambdaFinite : BiasedMetric.listLambda σ L hK ≠ ⊤ := by
            intro hlambda
            rw [hlambda] at hsum
            simp at hsum
          have hmulFinite :
              (2 * BiasedMetric.listLambda σ L hK : ENNReal) ≠ ⊤ :=
            ENNReal.mul_ne_top (by norm_num) hlambdaFinite
          have hreal := congrArg ENNReal.toReal hsum
          rw [ENNReal.toReal_add (by norm_num) hmulFinite,
            ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (le_trans (by norm_num) hmaxOne)] at hreal
          norm_num at hreal
          have hlambdaReal :
              (BiasedMetric.listLambda σ L hK).toReal =
                (((positiveMaximum σ L - 1) / 2 : ℚ) : ℝ) := by
            push_cast
            linarith
          have hlambda : BiasedMetric.listLambda σ L hK =
              ENNReal.ofReal
                (((positiveMaximum σ L - 1) / 2 : ℚ) : ℝ) := by
            rw [← hlambdaReal]
            exact (ENNReal.ofReal_toReal hlambdaFinite).symm
          simp [listEnergy, hzero, hunbounded, toENNReal, hlambda]

/-- `none` in the computed table is equivalent to infinite public energy. -/
theorem listEnergy_eq_none_iff {K : ℕ} (hK : 0 < K)
    (σ : Profile V C) (L : KList K C) :
    listEnergy σ L = none ↔ BiasedMetric.listLambda σ L hK = ⊤ := by
  constructor
  · intro hnone
    rw [← toENNReal_listEnergy hK σ L, hnone]
    rfl
  · intro htop
    cases henergy : listEnergy σ L with
    | none => rfl
    | some q =>
        have heq := toENNReal_listEnergy hK σ L
        rw [henergy, toENNReal, htop] at heq
        exact (ENNReal.ofReal_ne_top heq).elim

/-- A finite value returned by the computed table is nonnegative. -/
theorem listEnergy_nonneg_of_eq_some {K : ℕ} (hK : 0 < K)
    (σ : Profile V C) (L : KList K C) (q : ℚ)
    (henergy : listEnergy σ L = some q) : 0 ≤ q := by
  classical
  cases hzero : hasZeroObstruction σ L with
  | true => simp [listEnergy, hzero] at henergy
  | false =>
      cases hunbounded : hasUnboundedPositive σ L with
      | true => simp [listEnergy, hzero, hunbounded] at henergy
      | false =>
          have hprogram := finiteMetricProgramValue_eq_ofReal_positiveMaximum
            hK σ L hzero hunbounded
          have hprofile : profileDistortion σ (L.toLottery hK) =
              ENNReal.ofReal ((positiveMaximum σ L : ℚ) : ℝ) := by
            rw [LP.profileDistortion_eq_finiteMetricProgramValue]
            exact hprogram
          have hmaxOneR : (1 : ℝ) ≤ (positiveMaximum σ L : ℚ) := by
            have hone := BiasedMetric.one_le_profileDistortion
              σ (L.toLottery hK)
            rw [hprofile, ENNReal.one_le_ofReal] at hone
            exact hone
          have hmaxOneQ : (1 : ℚ) ≤ positiveMaximum σ L := by
            exact_mod_cast hmaxOneR
          simp [listEnergy, hzero, hunbounded] at henergy
          rw [← henergy]
          positivity

/-- Every finite public list energy yields a finite entry in the actual
LP-computed table. -/
theorem exists_finite_listEnergyTable {K : ℕ} (hK : 0 < K)
    (σ : Profile V C)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤) :
    ∃ (L : KList K C) (q : ℚ), listEnergy σ L = some q := by
  obtain ⟨L, hL⟩ := hfinite
  cases henergy : listEnergy σ L with
  | none =>
      exact (hL ((listEnergy_eq_none_iff hK σ L).1 henergy)).elim
  | some q => exact ⟨L, q, henergy⟩

/-- The exact real weight generated from the computed rational table equals
the manuscript's exact extended-real Gibbs weight state by state. -/
theorem rationalGibbsExactWeight_listEnergy {K : ℕ} (hK : 0 < K)
    (σ : Profile V C) (η : ℚ) (L : KList K C) :
    Computation.rationalGibbsExactWeight η (listEnergy σ) L =
      (Gibbs.rawWeight (η : ℝ)
        (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK) L).toReal := by
  cases henergy : listEnergy σ L with
  | none =>
      have htop := (listEnergy_eq_none_iff hK σ L).1 henergy
      simp [Computation.rationalGibbsExactWeight, henergy,
        htop]
  | some q =>
      have hq : 0 ≤ q := listEnergy_nonneg_of_eq_some hK σ L q henergy
      have hlambda := toENNReal_listEnergy hK σ L
      rw [henergy, toENNReal] at hlambda
      have hlambdaFinite : BiasedMetric.listLambda σ L hK ≠ ⊤ := by
        rw [← hlambda]
        exact ENNReal.ofReal_ne_top
      have hlambdaReal : (BiasedMetric.listLambda σ L hK).toReal = (q : ℝ) := by
        rw [← hlambda, ENNReal.toReal_ofReal]
        exact_mod_cast hq
      simp [Computation.rationalGibbsExactWeight, henergy,
        Gibbs.rawWeight_toReal, hlambdaFinite, hlambdaReal]

/-- The normalization of the exact computed rational weights is the exact
Gibbs distribution used in the manuscript. -/
theorem normalizedRationalGibbsExactWeight_eq_probability {K : ℕ}
    (hK : 0 < K) (σ : Profile V C) (η : ℚ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤) (L : KList K C) :
    Computation.rationalGibbsExactWeight η (listEnergy σ) L /
        ∑ other : KList K C,
          Computation.rationalGibbsExactWeight η (listEnergy σ) other =
      Gibbs.probability (η : ℝ)
        (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
        hfinite L := by
  have hsum :
      (∑ other : KList K C,
          Computation.rationalGibbsExactWeight η (listEnergy σ) other) =
        Gibbs.realPartition (η : ℝ)
          (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK) := by
    rw [Gibbs.realPartition, Gibbs.partition, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun other _ ↦
        rationalGibbsExactWeight_listEnergy hK σ η other
    · exact fun other _ ↦ Gibbs.rawWeight_ne_top (η : ℝ)
        (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK) other
  rw [rationalGibbsExactWeight_listEnergy hK σ η L, hsum,
    Gibbs.probability_apply]
  simp [div_eq_mul_inv]

/-- Certified range-reduced rational approximation of the exact manuscript
Gibbs distribution, using the energy table produced by the actual LP/ZLP
solvers. -/
theorem exists_rationalGibbsLottery_listEnergy_precision {K : ℕ}
    (hK : 0 < K) (σ : Profile V C) (η : ℚ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    let hcomputed := exists_finite_listEnergyTable hK σ hfinite
    ∃ precision : ℕ,
      (Computation.rationalGibbsLotteryGeneral
        η (listEnergy σ) precision hcomputed).l1Distance
          (Gibbs.probability (η : ℝ)
            (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
            hfinite) < ε ∧
        ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
          (Computation.rationalGibbsLotteryGeneral
            η (listEnergy σ) precision hcomputed).mass list = 0 := by
  dsimp only
  let hcomputed := exists_finite_listEnergyTable hK σ hfinite
  obtain ⟨precision, herror, hinfinite⟩ :=
    Computation.exists_rationalGibbsLotteryGeneral_precision
      η (listEnergy σ) hcomputed ε hε
  refine ⟨precision, ?_, ?_⟩
  · have htarget :
        (fun list : KList K C ↦
          Computation.rationalGibbsExactWeight η (listEnergy σ) list /
            ∑ other : KList K C,
              Computation.rationalGibbsExactWeight η
                (listEnergy σ) other) =
          Gibbs.probability (η : ℝ)
            (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
            hfinite := by
      funext list
      exact normalizedRationalGibbsExactWeight_eq_probability
        hK σ η hfinite list
    simpa only [htarget] using herror
  · intro list htop
    exact hinfinite list ((listEnergy_eq_none_iff hK σ list).2 htop)

end

end MetricVoting.LP.ComputedEnergy


