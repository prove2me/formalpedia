-- Prove2me | Definitions.hex_fe.hex_68.Def_MetricVoting_LP_PropC1
-- name    : MetricVoting_LP_PropC1
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:39:07.997532+00:00
-- url     : https://prove2.me/theorems/fe688a1c-db60-539b-8874-9ae762844706
-- title:
--   Certified computation theorem for Proposition C.1
-- statement:
--   This module connects the executable exact rational solver to the semantic
--   positive- and zero-optimum metric programs.  The solver trichotomy is stated
--   directly in terms of consistent pseudometrics and the uniform list lottery.

import Definitions.hex_1e.hex_c5.Def_MetricVoting_LP_MetricPrograms

/-!
# Certified computation theorem for Proposition C.1

This module connects the executable exact rational solver to the semantic
positive- and zero-optimum metric programs.  The solver trichotomy is stated
directly in terms of consistent pseudometrics and the uniform list lottery.
-/

set_option autoImplicit false

namespace MetricVoting.LP.PropC1

open scoped BigOperators ENNReal
open MetricEncoding
open FourierMotzkin Optimization RealOptimization

noncomputable section

universe u v

variable {V : Type u} {C : Type v}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

/-- Decode a concrete feasible `LP_o` vector into the corresponding distance
point. -/
def distancePointOfPositiveRows (sigma : Profile V C) (o : C)
    (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (positiveRow sigma o i) x) : DistancePoint sigma :=
  distancePointOfRows sigma x ((positiveRows_holds_iff sigma o x).1 hx).1

theorem distancePointOfPositiveRows_feasible (sigma : Profile V C) (o : C)
    (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (positiveRow sigma o i) x) :
    PositiveFeasible o (distancePointOfPositiveRows sigma o x hx) := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := (positiveRows_holds_iff sigma o x).1 hx
  constructor
  · unfold distancePointOfPositiveRows
    rw [candidateSocialCost_distancePointOfRows, h.2.1]
    exact div_self hcard.ne'
  · intro c
    unfold distancePointOfPositiveRows
    rw [candidateSocialCost_distancePointOfRows]
    exact (le_div_iff₀ hcard).2 (by simpa using h.2.2 c)

theorem distancePointOfPositiveRows_objective
    {K : ℕ} (hK : 0 < K) (sigma : Profile V C) (o : C)
    (L : KList K C) (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (positiveRow sigma o i) x) :
    lotterySocialCost
        (distancePointOfPositiveRows sigma o x hx).toConsistentPseudoMetric
        (L.toLottery hK) =
      realObjectiveValue (listObjectiveCoeff (V := V) L) x := by
  unfold distancePointOfPositiveRows
  exact lotterySocialCost_distancePointOfRows_eq_realObjectiveValue
    hK sigma L x ((positiveRows_holds_iff sigma o x).1 hx).1

/-- Rational and real feasibility coincide, and both have exactly the
manuscript's positive-optimum semantics. -/
theorem positiveSystem_rationalFeasible_iff
    (sigma : Profile V C) (o : C) :
    (positiveSystem sigma o).Feasible ↔
      ∃ d : DistancePoint sigma, PositiveFeasible o d := by
  rw [← positiveSystem_realFeasible_iff]
  exact (realFeasible_iff_rationalFeasible (positiveSystem sigma o)).symm

/-- The executable Boolean `ZLP_o` decision has exactly the manuscript's
zero-optimum obstruction semantics. -/
theorem zeroSystem_decideFeasible_iff {K : ℕ} (hK : 0 < K)
    (sigma : Profile V C) (o : C) (L : KList K C) :
    (zeroSystem sigma o L).decideFeasible = true ↔
      ∃ d : DistancePoint sigma, ZeroFeasible (L.toLottery hK) o d := by
  calc
    (zeroSystem sigma o L).decideFeasible = true ↔
        (zeroSystem sigma o L).Feasible :=
      FiniteSystem.decideFeasible_eq_true_iff _
    _ ↔ FeasibleAs (R := ℝ) (zeroSystem sigma o L) :=
      (realFeasible_iff_rationalFeasible (zeroSystem sigma o L)).symm
    _ ↔ ∃ d : DistancePoint sigma,
        ZeroFeasible (L.toLottery hK) o d :=
      zeroSystem_realFeasible_iff hK sigma o L

/-- Full semantic trichotomy of the exact `LP_o` solver.  In the optimal
branch the rational value is attained and bounds every real consistent
pseudometric; in the unbounded branch semantic costs exceed every real
threshold. -/
theorem positiveProgramSolve_spec {K : ℕ} (hK : 0 < K)
    (sigma : Profile V C) (o : C) (L : KList K C) :
    match solve (positiveSystem sigma o) (listObjectiveCoeff (V := V) L) with
    | .infeasible => ¬ ∃ d : DistancePoint sigma, PositiveFeasible o d
    | .unbounded =>
        ∀ M : ℝ, ∃ d : DistancePoint sigma,
          PositiveFeasible o d ∧
            M ≤ lotterySocialCost d.toConsistentPseudoMetric (L.toLottery hK)
    | .optimal q =>
        (∃ d : DistancePoint sigma,
          PositiveFeasible o d ∧
            lotterySocialCost d.toConsistentPseudoMetric (L.toLottery hK) = q) ∧
        ∀ d : DistancePoint sigma, PositiveFeasible o d →
          lotterySocialCost d.toConsistentPseudoMetric (L.toLottery hK) ≤ q := by
  have hs := solve_spec_real (positiveSystem sigma o)
    (listObjectiveCoeff (V := V) L)
  cases hsolve : solve (positiveSystem sigma o)
      (listObjectiveCoeff (V := V) L) with
  | infeasible =>
      rw [hsolve] at hs
      simp only at hs ⊢
      intro hexists
      apply hs
      exact (positiveSystem_realFeasible_iff sigma o).2 hexists
  | unbounded =>
      rw [hsolve] at hs
      simp only at hs ⊢
      intro M
      obtain ⟨x, hx, hM⟩ := hs M
      have hxrows : ∀ i, HoldsAs (positiveRow sigma o i) x := by
        simpa [positiveSystem] using hx
      let d := distancePointOfPositiveRows sigma o x hxrows
      refine ⟨d, distancePointOfPositiveRows_feasible sigma o x hxrows, ?_⟩
      rw [distancePointOfPositiveRows_objective hK sigma o L x hxrows]
      exact hM
  | optimal q =>
      rw [hsolve] at hs
      simp only at hs ⊢
      rcases hs with ⟨⟨x, hx, hobj⟩, hupper⟩
      have hxrows : ∀ i, HoldsAs (positiveRow sigma o i) x := by
        simpa [positiveSystem] using hx
      constructor
      · let d := distancePointOfPositiveRows sigma o x hxrows
        refine ⟨d, distancePointOfPositiveRows_feasible sigma o x hxrows, ?_⟩
        rw [distancePointOfPositiveRows_objective hK sigma o L x hxrows]
        exact hobj
      · intro d hd
        have hdrows : ∀ i,
            HoldsAs (positiveRow sigma o i) (encode d.value) :=
          (positiveRows_encode_iff sigma o d).2 hd
        have hdsystem : ∀ i,
            HoldsAs ((positiveSystem sigma o).row i) (encode d.value) := by
          simpa [positiveSystem] using hdrows
        calc
          lotterySocialCost d.toConsistentPseudoMetric (L.toLottery hK) =
              realObjectiveValue (listObjectiveCoeff (V := V) L)
                (encode d.value) :=
            lotterySocialCost_toLottery_eq_realObjectiveValue hK sigma d L
          _ ≤ q := hupper (encode d.value) hdsystem

/-- Exact row counts for the two concrete programs, including all metric,
ordinal, and normalization rows. -/
theorem concreteProgramRowCounts (sigma : Profile V C) (o : C)
    {K : ℕ} (L : KList K C) :
    Fintype.card (positiveSystem sigma o).Index =
        metricConstraintCount V C + 2 + Fintype.card C ∧
      Fintype.card (zeroSystem sigma o L).Index =
        metricConstraintCount V C + 3 := by
  constructor
  · change Fintype.card (PositiveRowIndex V C) =
      metricConstraintCount V C + 2 + Fintype.card C
    exact card_positiveRowIndex (V := V) (C := C)
  · change Fintype.card (ZeroRowIndex V C) = metricConstraintCount V C + 3
    exact card_zeroRowIndex (V := V) (C := C)

/-- Proposition C.1's LP computation layer, bundled without hiding any
unverified solver assumption.  The exact formulas imply the stated fixed-`K`
asymptotic bounds. -/
theorem finiteLPComputationCertified {K : ℕ} (hK : 0 < K)
    (sigma : Profile V C) (L : KList K C) :
    profileDistortion sigma (L.toLottery hK) =
        finiteMetricProgramValue (σ := sigma) (L.toLottery hK) ∧
      (∀ o : C, match solve (positiveSystem sigma o)
          (listObjectiveCoeff (V := V) L) with
        | .infeasible => ¬ ∃ d : DistancePoint sigma, PositiveFeasible o d
        | .unbounded =>
            ∀ M : ℝ, ∃ d : DistancePoint sigma,
              PositiveFeasible o d ∧
                M ≤ lotterySocialCost d.toConsistentPseudoMetric
                  (L.toLottery hK)
        | .optimal q =>
            (∃ d : DistancePoint sigma,
              PositiveFeasible o d ∧
                lotterySocialCost d.toConsistentPseudoMetric
                  (L.toLottery hK) = q) ∧
            ∀ d : DistancePoint sigma, PositiveFeasible o d →
              lotterySocialCost d.toConsistentPseudoMetric
                (L.toLottery hK) ≤ q) ∧
      (∀ o : C, (zeroSystem sigma o L).decideFeasible = true ↔
        ∃ d : DistancePoint sigma, ZeroFeasible (L.toLottery hK) o d) ∧
      listProgramCount (C := C) K =
        2 * Fintype.card C ^ (K + 1) ∧
      variableCount V C = (Fintype.card V + Fintype.card C) ^ 2 ∧
      triangleConstraintCount V C =
        (Fintype.card V + Fintype.card C) ^ 3 ∧
      (∀ o : C,
        Fintype.card (positiveSystem sigma o).Index =
          metricConstraintCount V C + 2 + Fintype.card C ∧
        Fintype.card (zeroSystem sigma o L).Index =
          metricConstraintCount V C + 3) := by
  refine ⟨profileDistortion_eq_finiteMetricProgramValue (L.toLottery hK),
    fun o ↦ positiveProgramSolve_spec hK sigma o L,
    fun o ↦ zeroSystem_decideFeasible_iff hK sigma o L,
    listProgramCount_eq K, ?_, triangleConstraintCount_eq V C, ?_⟩
  · rw [variableCount_eq_distanceVariableCount]
    exact distanceVariableCount_eq V C
  · exact fun o ↦ concreteProgramRowCounts sigma o L

end

end MetricVoting.LP.PropC1


