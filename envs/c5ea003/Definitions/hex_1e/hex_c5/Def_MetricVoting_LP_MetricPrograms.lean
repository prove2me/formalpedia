-- Prove2me | Definitions.hex_1e.hex_c5.Def_MetricVoting_LP_MetricPrograms
-- name    : MetricVoting_LP_MetricPrograms
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:29:07.106579+00:00
-- url     : https://prove2.me/theorems/1ec5ab27-e2c3-5025-b8f2-1366a0e2a84b
-- title:
--   Positive- and zero-optimum metric programs
-- statement:
--   This module adds the normalization rows from `LP_o` and `ZLP_o` to the
--   homogeneous rational metric encoding and proves exact semantic equivalence
--   with `PositiveFeasible` and `ZeroFeasible`.

import Definitions.hex_c4.hex_01.Def_MetricVoting_Baselines_RandomDictatorship
import Definitions.hex_aa.hex_aa.Def_MetricVoting_LP_MetricEncoding

/-!
# Positive- and zero-optimum metric programs

This module adds the normalization rows from `LP_o` and `ZLP_o` to the
homogeneous rational metric encoding and proves exact semantic equivalence
with `PositiveFeasible` and `ZeroFeasible`.
-/

set_option autoImplicit false

namespace MetricVoting.LP.MetricEncoding

open scoped BigOperators
open FourierMotzkin Optimization RealOptimization

noncomputable section

universe u v

variable {V : Type u} {C : Type v}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

theorem evalAs_neg_candidateSumCoeff (c : C)
    (x : Fin (variableCount V C) → ℝ) :
    (∑ i, (-(candidateSumCoeff (V := V) c i) : ℚ) * x i) =
      -∑ voter : V, decode x (Sum.inl voter) (Sum.inr c) := by
  push_cast
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (evalAs_candidateSumCoeff (V := V) c x)

theorem evalAs_neg_listObjectiveCoeff {K : ℕ} (L : KList K C)
    (x : Fin (variableCount V C) → ℝ) :
    (∑ i, (-(listObjectiveCoeff (V := V) L i) : ℚ) * x i) =
      -realObjectiveValue (listObjectiveCoeff (V := V) L) x := by
  unfold realObjectiveValue
  push_cast
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]

/-- Row indices for `LP_o`.  The nested sum keeps the index in the same
universe as the underlying finite voter and candidate types. -/
abbrev PositiveRowIndex (V : Type u) (C : Type v) :=
  MetricRowIndex V C ⊕ (Bool ⊕ C)

theorem card_positiveRowIndex :
    Fintype.card (PositiveRowIndex V C) =
      metricConstraintCount V C + 2 + Fintype.card C := by
  simp [PositiveRowIndex, card_metricRowIndex]
  ring

def positiveRow (sigma : Profile V C) (o : C) :
    PositiveRowIndex V C → Constraint (variableCount V C)
  | .inl i => metricRow sigma i
  | .inr (.inl false) =>
      { coeff := candidateSumCoeff o
        rhs := Fintype.card V }
  | .inr (.inl true) =>
      { coeff := fun i ↦ -candidateSumCoeff o i
        rhs := -(Fintype.card V : ℚ) }
  | .inr (.inr c) =>
      { coeff := fun i ↦ -candidateSumCoeff c i
        rhs := -(Fintype.card V : ℚ) }

/-- Concrete rational `LP_o` constraint system. -/
def positiveSystem (sigma : Profile V C) (o : C) :
    FiniteSystem (variableCount V C) := by
  classical
  exact
      { Index := PositiveRowIndex V C
        indexFintype := inferInstance
        indexDecidableEq := inferInstance
        row := positiveRow sigma o }

theorem positiveRows_holds_iff (sigma : Profile V C) (o : C)
    (x : Fin (variableCount V C) → ℝ) :
    (∀ i, HoldsAs (positiveRow sigma o i) x) ↔
      (∀ i, HoldsAs (metricRow sigma i) x) ∧
      (∑ voter : V, decode x (Sum.inl voter) (Sum.inr o)) =
        Fintype.card V ∧
      ∀ c : C, (Fintype.card V : ℝ) ≤
        ∑ voter : V, decode x (Sum.inl voter) (Sum.inr c) := by
  constructor
  · intro h
    refine ⟨fun i ↦ h (.inl i), ?_, ?_⟩
    · have hu := h (.inr (.inl false))
      have hl := h (.inr (.inl true))
      rw [HoldsAs, evalAs] at hu hl
      simp only [positiveRow] at hu hl
      rw [evalAs_candidateSumCoeff] at hu
      rw [evalAs_neg_candidateSumCoeff] at hl
      norm_num at hu hl
      linarith
    · intro c
      have hl := h (.inr (.inr c))
      rw [HoldsAs, evalAs] at hl
      simp only [positiveRow] at hl
      rw [evalAs_neg_candidateSumCoeff] at hl
      norm_num at hl
      linarith
  · rintro ⟨hmetric, hopt, hlower⟩ i
    rcases i with i | i
    · exact hmetric i
    · rcases i with b | c
      · cases b
        · rw [HoldsAs, evalAs]
          simp only [positiveRow]
          rw [evalAs_candidateSumCoeff]
          norm_num
          exact hopt.le
        · rw [HoldsAs, evalAs]
          simp only [positiveRow]
          rw [evalAs_neg_candidateSumCoeff]
          norm_num
          linarith
      · rw [HoldsAs, evalAs]
        simp only [positiveRow]
        rw [evalAs_neg_candidateSumCoeff]
        norm_num
        linarith [hlower c]

theorem candidateSocialCost_distancePointOfRows
    (sigma : Profile V C) (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (metricRow sigma i) x) (c : C) :
    candidateSocialCost (distancePointOfRows sigma x hx).toConsistentPseudoMetric c =
      (∑ voter : V, decode x (Sum.inl voter) (Sum.inr c)) /
        Fintype.card V := by
  unfold candidateSocialCost
  apply congrArg (fun z : ℝ ↦ z / Fintype.card V)
  apply Finset.sum_congr rfl
  intro voter _
  exact distancePointOfRows_value sigma x hx _ _

/-- The real feasible points of the concrete rational `LP_o` are exactly the
manuscript's normalized positive-optimum distance matrices. -/
theorem positiveSystem_realFeasible_iff (sigma : Profile V C) (o : C) :
    FeasibleAs (R := ℝ) (positiveSystem sigma o) ↔
      ∃ d : DistancePoint sigma, PositiveFeasible o d := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨x, hx⟩
    have hxrows : ∀ i, HoldsAs (positiveRow sigma o i) x := by
      simpa [positiveSystem] using hx
    have hx' := (positiveRows_holds_iff sigma o x).1 hxrows
    let d := distancePointOfRows sigma x hx'.1
    refine ⟨d, ?_, ?_⟩
    · rw [candidateSocialCost_distancePointOfRows]
      rw [hx'.2.1]
      exact div_self hcard.ne'
    · intro c
      rw [candidateSocialCost_distancePointOfRows]
      exact (le_div_iff₀ hcard).2 (by simpa using hx'.2.2 c)
  · rintro ⟨d, hd⟩
    let x := encode d.value
    have hxrows : ∀ i, HoldsAs (positiveRow sigma o i) x :=
      (positiveRows_holds_iff sigma o x).2 (by
        have hmetric := metricRows_encode_distancePoint sigma d
        refine ⟨hmetric, ?_, ?_⟩
        · have ho := hd.1
          unfold candidateSocialCost at ho
          have hsum : (∑ voter : V,
              decode x (Sum.inl voter) (Sum.inr o)) =
              ∑ voter : V, d.value (Sum.inl voter) (Sum.inr o) := by
            apply Finset.sum_congr rfl
            intro voter _
            simp [x]
          rw [hsum]
          have hdiv := (div_eq_iff hcard.ne').1 ho
          simpa using hdiv
        · intro c
          have hc := hd.2 c
          unfold candidateSocialCost at hc
          have hsum : (∑ voter : V,
              decode x (Sum.inl voter) (Sum.inr c)) =
              ∑ voter : V, d.value (Sum.inl voter) (Sum.inr c) := by
            apply Finset.sum_congr rfl
            intro voter _
            simp [x]
          rw [hsum]
          have hc' := (le_div_iff₀ hcard).1 hc
          change 1 * (Fintype.card V : ℝ) ≤
            ∑ voter : V, d.value (Sum.inl voter) (Sum.inr c) at hc'
          simpa using hc')
    refine ⟨x, ?_⟩
    simpa [positiveSystem] using hxrows

/-- Encoding a semantic positive-optimum point satisfies exactly the rows of
the corresponding concrete rational program. -/
theorem positiveRows_encode_iff (sigma : Profile V C) (o : C)
    (d : DistancePoint sigma) :
    (∀ i, HoldsAs (positiveRow sigma o i) (encode d.value)) ↔
      PositiveFeasible o d := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · intro hrows
    have h := (positiveRows_holds_iff sigma o (encode d.value)).1 hrows
    constructor
    · unfold candidateSocialCost
      change (∑ voter : V, d.value (Sum.inl voter) (Sum.inr o)) /
          Fintype.card V = 1
      simpa using congrArg (fun z : ℝ ↦ z / Fintype.card V) h.2.1
    · intro c
      unfold candidateSocialCost
      change 1 ≤ (∑ voter : V,
        d.value (Sum.inl voter) (Sum.inr c)) / Fintype.card V
      apply (le_div_iff₀ hcard).2
      simpa using h.2.2 c
  · intro hd
    apply (positiveRows_holds_iff sigma o (encode d.value)).2
    refine ⟨metricRows_encode_distancePoint sigma d, ?_, ?_⟩
    · have ho := hd.1
      unfold candidateSocialCost at ho
      change (∑ voter : V, d.value (Sum.inl voter) (Sum.inr o)) /
          Fintype.card V = 1 at ho
      have hsum := (div_eq_iff hcard.ne').1 ho
      simpa using hsum
    · intro c
      have hc := hd.2 c
      unfold candidateSocialCost at hc
      change 1 ≤ (∑ voter : V,
        d.value (Sum.inl voter) (Sum.inr c)) / Fintype.card V at hc
      have hsum := (le_div_iff₀ hcard).1 hc
      simpa using hsum

/-- Row indices for `ZLP_o`: metric rows, two equality directions, and the
positive-objective row. -/
abbrev ZeroRowIndex (V : Type u) (C : Type v) :=
  MetricRowIndex V C ⊕ (Bool ⊕ Unit)

theorem card_zeroRowIndex :
    Fintype.card (ZeroRowIndex V C) = metricConstraintCount V C + 3 := by
  simp [ZeroRowIndex, card_metricRowIndex]

def zeroRow {K : ℕ} (sigma : Profile V C) (o : C) (L : KList K C) :
    ZeroRowIndex V C → Constraint (variableCount V C)
  | .inl i => metricRow sigma i
  | .inr (.inl false) =>
      { coeff := candidateSumCoeff o
        rhs := 0 }
  | .inr (.inl true) =>
      { coeff := fun i ↦ -candidateSumCoeff o i
        rhs := 0 }
  | .inr (.inr _) =>
      { coeff := fun i ↦ -listObjectiveCoeff (V := V) L i
        rhs := -1 }

/-- Concrete rational `ZLP_o` constraint system. -/
def zeroSystem {K : ℕ} (sigma : Profile V C) (o : C) (L : KList K C) :
    FiniteSystem (variableCount V C) := by
  classical
  exact
      { Index := ZeroRowIndex V C
        indexFintype := inferInstance
        indexDecidableEq := inferInstance
        row := zeroRow sigma o L }

theorem zeroRows_holds_iff {K : ℕ} (sigma : Profile V C) (o : C)
    (L : KList K C) (x : Fin (variableCount V C) → ℝ) :
    (∀ i, HoldsAs (zeroRow sigma o L i) x) ↔
      (∀ i, HoldsAs (metricRow sigma i) x) ∧
      (∑ voter : V, decode x (Sum.inl voter) (Sum.inr o)) = 0 ∧
      1 ≤ realObjectiveValue (listObjectiveCoeff (V := V) L) x := by
  constructor
  · intro h
    refine ⟨fun i ↦ h (.inl i), ?_, ?_⟩
    · have hu := h (.inr (.inl false))
      have hl := h (.inr (.inl true))
      rw [HoldsAs, evalAs] at hu hl
      simp only [zeroRow] at hu hl
      rw [evalAs_candidateSumCoeff] at hu
      rw [evalAs_neg_candidateSumCoeff] at hl
      norm_num at hu hl
      linarith
    · have hl := h (.inr (.inr ()))
      rw [HoldsAs, evalAs] at hl
      simp only [zeroRow] at hl
      rw [evalAs_neg_listObjectiveCoeff] at hl
      norm_num at hl
      linarith
  · rintro ⟨hmetric, hopt, hobj⟩ i
    rcases i with i | i
    · exact hmetric i
    · rcases i with b | _
      · cases b
        · rw [HoldsAs, evalAs]
          simp only [zeroRow]
          rw [evalAs_candidateSumCoeff, hopt]
          norm_num
        · rw [HoldsAs, evalAs]
          simp only [zeroRow]
          rw [evalAs_neg_candidateSumCoeff, hopt]
          norm_num
      · rw [HoldsAs, evalAs]
        simp only [zeroRow]
        rw [evalAs_neg_listObjectiveCoeff]
        norm_num
        linarith

theorem lotterySocialCost_toLottery_eq_realObjectiveValue
    {K : ℕ} (hK : 0 < K) (sigma : Profile V C)
    (d : DistancePoint sigma) (L : KList K C) :
    lotterySocialCost d.toConsistentPseudoMetric (L.toLottery hK) =
      realObjectiveValue (listObjectiveCoeff (V := V) L) (encode d.value) := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [realObjectiveValue_listObjectiveCoeff]
  unfold lotterySocialCost
  have havg := RandomDictatorship.expectation_map_uniform_eq_finiteAverage
    (V := Fin K) L (candidateSocialCost d.toConsistentPseudoMetric)
  change Lottery.expectation (L.toLottery hK)
      (candidateSocialCost d.toConsistentPseudoMetric) = _
  rw [show L.toLottery hK = PMF.map L (PMF.uniformOfFintype (Fin K)) by rfl]
  rw [havg]
  unfold finiteAverage candidateSocialCost
  simp_rw [decode_encode]
  rw [← Finset.sum_div]
  rw [div_div]
  simp only [Fintype.card_fin]
  rw [one_div, inv_mul_eq_div]
  congr 1

/-- The objective value of any feasible metric-row vector is the lottery
social cost of the distance point decoded from that same vector. -/
theorem lotterySocialCost_distancePointOfRows_eq_realObjectiveValue
    {K : ℕ} (hK : 0 < K) (sigma : Profile V C)
    (L : KList K C) (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (metricRow sigma i) x) :
    lotterySocialCost (distancePointOfRows sigma x hx).toConsistentPseudoMetric
        (L.toLottery hK) =
      realObjectiveValue (listObjectiveCoeff (V := V) L) x := by
  rw [lotterySocialCost_toLottery_eq_realObjectiveValue hK sigma
    (distancePointOfRows sigma x hx) L]
  change realObjectiveValue (listObjectiveCoeff (V := V) L)
      (encode (fun a b ↦ decode x a b)) = _
  rw [encode_decode]

/-- Encoding a semantic zero-optimum obstruction satisfies exactly the rows
of the corresponding concrete rational feasibility program. -/
theorem zeroRows_encode_iff {K : ℕ} (hK : 0 < K)
    (sigma : Profile V C) (o : C) (L : KList K C)
    (d : DistancePoint sigma) :
    (∀ i, HoldsAs (zeroRow sigma o L i) (encode d.value)) ↔
      ZeroFeasible (L.toLottery hK) o d := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · intro hrows
    have h := (zeroRows_holds_iff sigma o L (encode d.value)).1 hrows
    constructor
    · unfold candidateSocialCost
      change (∑ voter : V, d.value (Sum.inl voter) (Sum.inr o)) /
          Fintype.card V = 0
      simpa using h.2.1
    · rw [lotterySocialCost_toLottery_eq_realObjectiveValue hK sigma d L]
      exact h.2.2
  · intro hd
    apply (zeroRows_holds_iff sigma o L (encode d.value)).2
    refine ⟨metricRows_encode_distancePoint sigma d, ?_, ?_⟩
    · have ho := hd.1
      unfold candidateSocialCost at ho
      change (∑ voter : V, d.value (Sum.inl voter) (Sum.inr o)) /
          Fintype.card V = 0 at ho
      simpa using ((div_eq_zero_iff).1 ho |>.resolve_right hcard.ne')
    · rw [← lotterySocialCost_toLottery_eq_realObjectiveValue hK sigma d L]
      exact hd.2

/-- The real feasible points of `ZLP_o` are exactly the zero-optimum
positive-list-cost obstructions from the semantic characterization. -/
theorem zeroSystem_realFeasible_iff {K : ℕ} (hK : 0 < K)
    (sigma : Profile V C) (o : C) (L : KList K C) :
    FeasibleAs (R := ℝ) (zeroSystem sigma o L) ↔
      ∃ d : DistancePoint sigma, ZeroFeasible (L.toLottery hK) o d := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨x, hx⟩
    have hxrows : ∀ i, HoldsAs (zeroRow sigma o L i) x := by
      simpa [zeroSystem] using hx
    have hx' := (zeroRows_holds_iff sigma o L x).1 hxrows
    let d := distancePointOfRows sigma x hx'.1
    refine ⟨d, ?_, ?_⟩
    · rw [candidateSocialCost_distancePointOfRows, hx'.2.1]
      simp
    · rw [lotterySocialCost_toLottery_eq_realObjectiveValue hK sigma d L]
      have hdx : encode d.value = x := by
        dsimp only [d]
        exact encode_decode x
      rw [hdx]
      exact hx'.2.2
  · rintro ⟨d, hd⟩
    let x := encode d.value
    have hxrows : ∀ i, HoldsAs (zeroRow sigma o L i) x :=
      (zeroRows_holds_iff sigma o L x).2 (by
        refine ⟨metricRows_encode_distancePoint sigma d, ?_, ?_⟩
        · have ho := hd.1
          unfold candidateSocialCost at ho
          have hsum : (∑ voter : V,
              decode x (Sum.inl voter) (Sum.inr o)) =
              ∑ voter : V, d.value (Sum.inl voter) (Sum.inr o) := by
            apply Finset.sum_congr rfl
            intro voter _
            simp [x]
          rw [hsum]
          have hzero := (div_eq_zero_iff).1 ho
          rcases hzero with hzero | hcardzero
          · exact hzero
          · exact (hcard.ne' hcardzero).elim
        · rw [← lotterySocialCost_toLottery_eq_realObjectiveValue hK sigma d L]
          exact hd.2)
    refine ⟨x, ?_⟩
    simpa [zeroSystem] using hxrows

end

end MetricVoting.LP.MetricEncoding


