-- Prove2me | Definitions.hex_17.hex_a0.Def_MetricVoting_LP_RealTemperatureApproximation
-- name    : MetricVoting_LP_RealTemperatureApproximation
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:58:23.063816+00:00
-- url     : https://prove2.me/theorems/17a05c9b-447d-58b7-ac2e-13d4f36ece88
-- title:
--   Rational Gibbs approximation at a real temperature
-- statement:
--   The LP computation produces an extended rational energy table, whereas the
--   inverse temperature in the manuscript is real-valued because it contains a
--   logarithm.  This file bridges those two representations.  It first proves
--   continuity of every finite Gibbs probability in the inverse temperature.  A
--   nearby rational inverse temperature can therefore be chosen, after which the
--   certified range-reduced rational evaluator applies to the actual LP table.

import Definitions.hex_12.hex_4a.Def_MetricVoting_Gibbs_Distortion
import Definitions.hex_47.hex_33.Def_MetricVoting_Gibbs_WeightedStability
import Definitions.hex_1d.hex_45.Def_MetricVoting_LP_ComputedEnergy

/-!
# Rational Gibbs approximation at a real temperature

The LP computation produces an extended rational energy table, whereas the
inverse temperature in the manuscript is real-valued because it contains a
logarithm.  This file bridges those two representations.  It first proves
continuity of every finite Gibbs probability in the inverse temperature.  A
nearby rational inverse temperature can therefore be chosen, after which the
certified range-reduced rational evaluator applies to the actual LP table.
-/

set_option autoImplicit false

namespace MetricVoting.LP.ComputedEnergy

open scoped BigOperators ENNReal

noncomputable section

universe u v

variable {V : Type u} {C : Type v}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

namespace Temperature

variable {Ω : Type*} [Fintype Ω]

/-- The real partition function is continuous in the inverse temperature,
including when some states have infinite energy. -/
theorem continuous_realPartition (E : Ω → ENNReal) :
    Continuous (fun η : ℝ ↦ Gibbs.realPartition η E) := by
  have hrepresentation :
      (fun η : ℝ ↦ Gibbs.realPartition η E) =
        fun η : ℝ ↦ ∑ ω : Ω,
          if E ω = ⊤ then 0 else Real.exp (-η * (E ω).toReal) := by
    funext η
    rw [Gibbs.realPartition_eq_sum_rawWeight]
    exact Finset.sum_congr rfl fun ω _ ↦ Gibbs.rawWeight_toReal η E ω
  rw [hrepresentation]
  apply continuous_finsetSum
  intro ω _
  by_cases hω : E ω = ⊤
  · simp only [hω, if_true]
    exact continuous_const
  · simp only [hω, if_false]
    exact Real.continuous_exp.comp (continuous_id.neg.mul_const (E ω).toReal)

/-- Every Gibbs probability is continuous in the inverse temperature. -/
theorem continuous_probability (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) :
    Continuous (fun η : ℝ ↦ Gibbs.probability η E hfinite ω) := by
  by_cases hω : E ω = ⊤
  · have hzero :
        (fun η : ℝ ↦ Gibbs.probability η E hfinite ω) = fun _ ↦ 0 := by
      funext η
      exact Gibbs.probability_apply_of_infinite η E hfinite ω hω
    rw [hzero]
    exact continuous_const
  · have hquotient : Continuous (fun η : ℝ ↦
        Real.exp (-η * (E ω).toReal) / Gibbs.realPartition η E) := by
      apply Continuous.div
      · exact Real.continuous_exp.comp
          (continuous_id.neg.mul_const (E ω).toReal)
      · exact continuous_realPartition E
      · intro η
        exact ne_of_gt (Gibbs.realPartition_pos η E hfinite)
    have heq :
        (fun η : ℝ ↦ Gibbs.probability η E hfinite ω) =
          fun η : ℝ ↦
            Real.exp (-η * (E ω).toReal) / Gibbs.realPartition η E := by
      funext η
      exact Gibbs.probability_apply_of_finite η E hfinite ω hω
    rw [heq]
    exact hquotient

/-- The finite `ℓ¹` distance between Gibbs laws at two inverse temperatures. -/
def probabilityL1Distance (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (η η' : ℝ) : ℝ :=
  ∑ ω : Ω,
    |Gibbs.probability η E hfinite ω -
      Gibbs.probability η' E hfinite ω|

/-- The `ℓ¹` distance to a fixed Gibbs law is continuous in temperature. -/
theorem continuous_probabilityL1Distance (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (η : ℝ) :
    Continuous (fun η' : ℝ ↦ probabilityL1Distance E hfinite η' η) := by
  unfold probabilityL1Distance
  apply continuous_finsetSum
  intro ω _
  exact ((continuous_probability E hfinite ω).sub continuous_const).abs

@[simp]
theorem probabilityL1Distance_self (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (η : ℝ) :
    probabilityL1Distance E hfinite η η = 0 := by
  simp [probabilityL1Distance]

/-- A certified absolute-error radius for replacing a real inverse
temperature by a rational one.  Any rational `q` satisfying the displayed
`|q - η|` bound gives the requested `ℓ¹` accuracy. -/
theorem exists_temperatureRadius_probabilityL1Distance_lt
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (η ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ,
      |(q : ℝ) - η| < δ →
        probabilityL1Distance E hfinite (q : ℝ) η < ε := by
  let g : ℝ → ℝ := fun η' ↦ probabilityL1Distance E hfinite η' η
  have hg : ContinuousAt g η :=
    (continuous_probabilityL1Distance E hfinite η).continuousAt
  rw [Metric.continuousAt_iff] at hg
  obtain ⟨δ, hδ, hclose⟩ := hg ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  have hresult := hclose (show dist (q : ℝ) η < δ by
    simpa only [Real.dist_eq] using hq)
  rw [Real.dist_eq] at hresult
  have hgη : g η = 0 := probabilityL1Distance_self E hfinite η
  rw [hgη, sub_zero, abs_of_nonneg] at hresult
  · exact hresult
  · unfold g probabilityL1Distance
    exact Finset.sum_nonneg fun ω _ ↦ abs_nonneg _

/-- A fixed positive radius extracted from temperature continuity.  Keeping
the radius as a named quantity lets a certified rational interval computation
state exactly the absolute-error obligation it must discharge. -/
noncomputable def probabilityTemperatureRadius
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (η ε : ℝ) (hε : 0 < ε) : ℝ :=
  Classical.choose
    (exists_temperatureRadius_probabilityL1Distance_lt
      E hfinite η ε hε)

theorem probabilityTemperatureRadius_pos
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (η ε : ℝ) (hε : 0 < ε) :
    0 < probabilityTemperatureRadius E hfinite η ε hε :=
  (Classical.choose_spec
    (exists_temperatureRadius_probabilityL1Distance_lt
      E hfinite η ε hε)).1

/-- Soundness of the named temperature radius for an explicit rational
approximation. -/
theorem probabilityL1Distance_lt_of_abs_sub_lt_temperatureRadius
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (η ε : ℝ) (hε : 0 < ε) (q : ℚ)
    (hq : |(q : ℝ) - η| <
      probabilityTemperatureRadius E hfinite η ε hε) :
    probabilityL1Distance E hfinite (q : ℝ) η < ε :=
  (Classical.choose_spec
    (exists_temperatureRadius_probabilityL1Distance_lt
      E hfinite η ε hε)).2 q hq

/-- Rational inverse temperatures approximate an arbitrary real inverse
temperature in the `ℓ¹` distance between the corresponding Gibbs laws. -/
theorem exists_rational_temperature_probabilityL1Distance_lt
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (η ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ,
      probabilityL1Distance E hfinite (q : ℝ) η < ε := by
  obtain ⟨δ, hδ, hclose⟩ :=
    exists_temperatureRadius_probabilityL1Distance_lt
      E hfinite η ε hε
  obtain ⟨q : ℚ, hqLower, hqUpper⟩ :=
    exists_rat_btwn (show η - δ < η + δ by linarith)
  refine ⟨q, hclose q ?_⟩
  rw [abs_lt]
  constructor <;> linarith

/-- Triangle inequality connecting a rational lottery evaluated at one
temperature to the exact Gibbs law at another temperature. -/
theorem rationalLottery_l1Distance_probability_le
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤)
    (Q : Computation.RationalLottery Ω) (η' η : ℝ) :
    Q.l1Distance (Gibbs.probability η E hfinite) ≤
      Q.l1Distance (Gibbs.probability η' E hfinite) +
        probabilityL1Distance E hfinite η' η := by
  unfold Computation.RationalLottery.l1Distance probabilityL1Distance
  calc
    ∑ ω : Ω, |(Q.mass ω : ℝ) - Gibbs.probability η E hfinite ω| ≤
        ∑ ω : Ω,
          (|(Q.mass ω : ℝ) - Gibbs.probability η' E hfinite ω| +
            |Gibbs.probability η' E hfinite ω -
              Gibbs.probability η E hfinite ω|) := by
      exact Finset.sum_le_sum fun ω _ ↦ abs_sub_le _ _ _
    _ =
        (∑ ω : Ω,
          |(Q.mass ω : ℝ) - Gibbs.probability η' E hfinite ω|) +
        ∑ ω : Ω,
          |Gibbs.probability η' E hfinite ω -
            Gibbs.probability η E hfinite ω| := by
      rw [Finset.sum_add_distrib]

end Temperature

/-- Given an explicit rational inverse temperature whose Gibbs law is already
certified close to the target real-temperature law, the actual LP-table
evaluator reaches the requested total error at some finite precision. -/
theorem exists_rationalGibbsLottery_listEnergy_realTemperature_of_temperatureError
    {K : ℕ} (hK : 0 < K) (σ : Profile V C) (η : ℝ) (q : ℚ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε)
    (htemperature :
      Temperature.probabilityL1Distance
        (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
        hfinite (q : ℝ) η < ε / 2) :
    let hcomputed := exists_finite_listEnergyTable hK σ hfinite
    ∃ precision : ℕ,
      (Computation.rationalGibbsLotteryGeneral
        q (listEnergy σ) precision hcomputed).l1Distance
          (Gibbs.probability η
            (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
            hfinite) < ε ∧
        ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
          (Computation.rationalGibbsLotteryGeneral
            q (listEnergy σ) precision hcomputed).mass list = 0 := by
  dsimp only
  obtain ⟨precision, hevaluator, hinfinite⟩ :=
    exists_rationalGibbsLottery_listEnergy_precision
      hK σ q hfinite (ε / 2) (by linarith)
  refine ⟨precision, ?_, hinfinite⟩
  have htriangle := Temperature.rationalLottery_l1Distance_probability_le
    (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
    hfinite
    (Computation.rationalGibbsLotteryGeneral q (listEnergy σ) precision
      (exists_finite_listEnergyTable hK σ hfinite))
    (q : ℝ) η
  exact lt_of_le_of_lt htriangle (by linarith)

/-- Direct interval-oracle interface: an explicit rational temperature `q`
and a proof of its absolute error against the named certified radius suffice
to run the actual LP-table evaluator at `q`. -/
theorem exists_rationalGibbsLottery_listEnergy_realTemperature_of_abs_sub_lt
    {K : ℕ} (hK : 0 < K) (σ : Profile V C) (η : ℝ) (q : ℚ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε)
    (hq : |(q : ℝ) - η| <
      Temperature.probabilityTemperatureRadius
        (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
        hfinite η (ε / 2) (by linarith)) :
    let hcomputed := exists_finite_listEnergyTable hK σ hfinite
    ∃ precision : ℕ,
      (Computation.rationalGibbsLotteryGeneral
        q (listEnergy σ) precision hcomputed).l1Distance
          (Gibbs.probability η
            (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
            hfinite) < ε ∧
        ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
          (Computation.rationalGibbsLotteryGeneral
            q (listEnergy σ) precision hcomputed).mass list = 0 := by
  apply exists_rationalGibbsLottery_listEnergy_realTemperature_of_temperatureError
    hK σ η q hfinite ε hε
  exact
    Temperature.probabilityL1Distance_lt_of_abs_sub_lt_temperatureRadius
      (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
      hfinite η (ε / 2) (by linarith) q hq

/-- Constructive-style interface for a rational interval oracle.  It returns
a positive target radius; every explicit rational `q` certified to lie in
that radius can be fed to the concrete LP-table evaluator, which then reaches
the requested real-temperature accuracy at some finite precision. -/
theorem exists_temperatureRadius_rationalGibbsLottery_listEnergy_precision
    {K : ℕ} (hK : 0 < K) (σ : Profile V C) (η : ℝ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    let hcomputed := exists_finite_listEnergyTable hK σ hfinite
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ,
      |(q : ℝ) - η| < δ →
        ∃ precision : ℕ,
          (Computation.rationalGibbsLotteryGeneral
            q (listEnergy σ) precision hcomputed).l1Distance
              (Gibbs.probability η
                (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
                hfinite) < ε ∧
            ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
              (Computation.rationalGibbsLotteryGeneral
                q (listEnergy σ) precision hcomputed).mass list = 0 := by
  dsimp only
  let E : KList K C → ENNReal :=
    fun list ↦ BiasedMetric.listLambda σ list hK
  obtain ⟨δ, hδ, htemperature⟩ :=
    Temperature.exists_temperatureRadius_probabilityL1Distance_lt
      E hfinite η (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  apply exists_rationalGibbsLottery_listEnergy_realTemperature_of_temperatureError
    hK σ η q hfinite ε hε
  simpa [E] using htemperature q hq

/-- Certified approximation of a real-temperature Gibbs distribution using
the range-reduced evaluator on the actual rational LP/ZLP energy table.  The
rational temperature and the precision are both exposed, so the resulting
lottery is the output of the concrete evaluator rather than a density-only
rational lottery. -/
theorem exists_rationalGibbsLottery_listEnergy_realTemperature_precision
    {K : ℕ} (hK : 0 < K) (σ : Profile V C) (η : ℝ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    let hcomputed := exists_finite_listEnergyTable hK σ hfinite
    ∃ (q : ℚ) (precision : ℕ),
      (Computation.rationalGibbsLotteryGeneral
        q (listEnergy σ) precision hcomputed).l1Distance
          (Gibbs.probability η
            (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
            hfinite) < ε ∧
        ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
          (Computation.rationalGibbsLotteryGeneral
            q (listEnergy σ) precision hcomputed).mass list = 0 := by
  dsimp only
  let E : KList K C → ENNReal :=
    fun list ↦ BiasedMetric.listLambda σ list hK
  obtain ⟨q, htemperature⟩ :=
    Temperature.exists_rational_temperature_probabilityL1Distance_lt
      E hfinite η (ε / 2) (by linarith)
  obtain ⟨precision, hevaluator, hinfinite⟩ :=
    exists_rationalGibbsLottery_listEnergy_precision
      hK σ q hfinite (ε / 2) (by linarith)
  let hcomputed := exists_finite_listEnergyTable hK σ hfinite
  let Q := Computation.rationalGibbsLotteryGeneral
    q (listEnergy σ) precision hcomputed
  have hevaluator' :
      Q.l1Distance
        (Gibbs.probability (q : ℝ)
          (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
          hfinite) < ε / 2 := by
    simpa [Q, hcomputed] using hevaluator
  have hinfinite' : ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
      Q.mass list = 0 := by
    simpa [Q, hcomputed] using hinfinite
  refine ⟨q, precision, ?_, hinfinite'⟩
  change Q.l1Distance (Gibbs.probability η E hfinite) < ε
  unfold Computation.RationalLottery.l1Distance at hevaluator' ⊢
  unfold Temperature.probabilityL1Distance at htemperature
  calc
    ∑ list : KList K C,
        |(Q.mass list : ℝ) -
          Gibbs.probability η E hfinite list| ≤
        ∑ list : KList K C,
          (|(Q.mass list : ℝ) -
              Gibbs.probability (q : ℝ) E hfinite list| +
            |Gibbs.probability (q : ℝ) E hfinite list -
              Gibbs.probability η E hfinite list|) := by
      exact Finset.sum_le_sum fun list _ ↦ abs_sub_le _ _ _
    _ =
        (∑ list : KList K C,
          |(Q.mass list : ℝ) -
              Gibbs.probability (q : ℝ) E hfinite list|) +
        ∑ list : KList K C,
          |Gibbs.probability (q : ℝ) E hfinite list -
            Gibbs.probability η E hfinite list| := by
      rw [Finset.sum_add_distrib]
    _ < ε := by
      dsimp [E] at hevaluator' htemperature ⊢
      linarith

/-- Specialization of the real-temperature bridge to the manuscript inverse
temperature `listInverseTemperature K m γ u`. -/
theorem exists_rationalGibbsLottery_listEnergy_manuscriptTemperature_precision
    {K : ℕ} (hK : 0 < K) (σ : Profile V C) (γ u ε : ℝ)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤)
    (hε : 0 < ε) :
    let hcomputed := exists_finite_listEnergyTable hK σ hfinite
    ∃ (q : ℚ) (precision : ℕ),
      (Computation.rationalGibbsLotteryGeneral
        q (listEnergy σ) precision hcomputed).l1Distance
          (Gibbs.probability
            (Gibbs.listInverseTemperature K (Fintype.card C) γ u)
            (fun list : KList K C ↦ BiasedMetric.listLambda σ list hK)
            hfinite) < ε ∧
        ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
          (Computation.rationalGibbsLotteryGeneral
            q (listEnergy σ) precision hcomputed).mass list = 0 := by
  exact exists_rationalGibbsLottery_listEnergy_realTemperature_precision
    hK σ (Gibbs.listInverseTemperature K (Fintype.card C) γ u)
      hfinite ε hε

end

end MetricVoting.LP.ComputedEnergy


