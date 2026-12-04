-- Prove2me | Definitions.hex_71.hex_af.Def_MetricVoting_CameraReady_Statements
-- name    : MetricVoting_CameraReady_Statements
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:30:29.860778+00:00
-- url     : https://prove2.me/theorems/71af9a7e-0838-5266-87ee-628ac9c723ed
-- title:
--   Distortion, deletion sensitivity, and winner privacy in metric voting
-- statement:
--   Defines the voting rules and guarantees used in the seven theorem statements.

import Definitions.hex_83.hex_12.Def_MetricVoting_AAAI

set_option autoImplicit false

namespace MetricVoting.Proposed

noncomputable section

universe v

abbrev OrdinalRule :=
  (C : Type v) → [Fintype C] → [Nonempty C] → RuleFamily.{0, v} C

def paperGap : ℝ := 7 * Upstream.absoluteGoodListGap / 4

def HasDistortionAtMost {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (bound : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V],
    ruleDistortion (RuleFamily.fixed (V := V) F) ≤ ENNReal.ofReal bound

def WinnerDP {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (n : ℕ) (hn : 0 < n) (ε δ : ℝ) : Prop :=
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  ApproxDifferentiallyPrivate (RuleFamily.fixed (V := Fin n) F) ε δ

def logRate (m n : ℕ) : ℝ := Real.log (m : ℝ) / (n : ℝ)

def DeletionSensitivityAtMost {C : Type v} [Fintype C] [Nonempty C]
    (F : RuleFamily.{0, v} C) (V : Type) [Fintype V] [Nonempty V]
    (hn : 2 ≤ Fintype.card V) (bound : ℝ) : Prop :=
  ∀ (σ : Profile V C) (d : ConsistentPseudoMetric σ), 0 < optimalSocialCost d →
    ∀ voter : V,
      letI : Fintype {w : V // w ≠ voter} := Fintype.ofFinite _
      letI : Nonempty {w : V // w ≠ voter} :=
        SensitivityBoundary.remainingVotersNonempty voter hn
      Sensitivity.normalizedDeletionDistance F σ d voter ≤ ENNReal.ofReal bound

def SimultaneousGuarantees (F : OrdinalRule.{v}) : Prop :=
  ∃ (A B : ℝ) (N : ℕ), 0 < A ∧ 0 < B ∧ 2 ≤ N ∧
    ∀ (C : Type v) [Fintype C] [Nonempty C],
      HasDistortionAtMost (F C) (3 - paperGap) ∧
      ∀ (V : Type) [Fintype V] [Nonempty V],
        let n := Fintype.card V
        let r := logRate (Fintype.card C) n
        (∀ hn : 2 ≤ n, DeletionSensitivityAtMost (F C) V hn (A * min 1 r)) ∧
        (N ≤ n → ApproxDifferentiallyPrivate
          (RuleFamily.fixed (V := V) (F C)) (B * r) (1 / (n : ℝ)))

def SimultaneousUpperBound : Prop :=
  ∃ F : OrdinalRule.{v}, SimultaneousGuarantees F

abbrev baseListLength : ℕ :=
  Upstream.mixedBoundedRandomnessListLength Upstream.boundedMaximalListLength

abbrev baseListLength_pos : 0 < baseListLength :=
  Upstream.mixedBoundedRandomnessListLength_pos _ Upstream.boundedMaximalListLength_pos

def baseEnergyCutoff : ℝ := 1 - Upstream.absoluteGoodListGap / 2

def baseInverseTemperature (m : ℕ) : ℝ :=
  let γ := Upstream.absoluteGoodListGap
  let a := BiasedMetric.ratioChangeCoefficient baseListLength baseEnergyCutoff
  let H := Real.log (32 * a / γ)
  8 / γ * ((baseListLength : ℝ) * Real.log (m : ℝ) + H)

def baseListWeight (m : ℕ) (energy : ENNReal) : ℝ :=
  if energy = ⊤ then 0
  else max 0 (Real.exp (baseInverseTemperature m * (baseEnergyCutoff - energy.toReal)) - 1)

def UsesSubtractedExponentialRule (F : OrdinalRule.{v}) : Prop :=
  ∀ (C : Type v) [Fintype C] [Nonempty C] (V : Type) [Fintype V] [Nonempty V]
    (σ : Profile V C),
    let p := (F C).outcome σ
    if Fintype.card C = 1 then ∀ c : C, Lottery.realMass p c = 1
    else
      let w (L : KList baseListLength C) :=
        baseListWeight (Fintype.card C) (BiasedMetric.listLambda σ L baseListLength_pos)
      let Z := ∑ L : KList baseListLength C, w L
      0 < Z ∧ ∀ c : C, Lottery.realMass p c =
        ∑ L : KList baseListLength C, (w L / Z) * Lottery.realMass (L.toLottery baseListLength_pos) c

def SubtractedExponentialUpperBound : Prop :=
  ∃ F : OrdinalRule.{v}, UsesSubtractedExponentialRule F ∧ SimultaneousGuarantees F

def SensitivityLowerBound : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 2 →
    ∃ (a : ℝ) (M : ℕ), 0 < a ∧
      ∀ (C : Type v) [Fintype C] [Nonempty C], M ≤ Fintype.card C →
        ∀ (G : RuleFamily.{0, v} C), HasDistortionAtMost G (3 - α) →
          ∀ (n : ℕ) (hn : 2 ≤ n),
            ENNReal.ofReal (a * min 1 (logRate (Fintype.card C) n)) ≤
              Sensitivity.worstCaseSensitivity G n hn

def PrivacyLowerBound : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 2 →
    ∃ (b : ℝ) (M N : ℕ), 0 < b ∧
      ∀ (C : Type v) [Fintype C] [Nonempty C], M ≤ Fintype.card C →
        ∀ (G : RuleFamily.{0, v} C), HasDistortionAtMost G (3 - α) →
          ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
            ∀ ε δ : ℝ, WinnerDP G n hn ε δ →
              ε < b * logRate (Fintype.card C) n → 1 / (n : ℝ) < δ

theorem winnerDP_delta_lower_iff_epsilon_lower
    {C : Type v} [Fintype C] [Nonempty C] (G : RuleFamily.{0, v} C)
    (n : ℕ) (hn : 0 < n) (threshold cutoff : ℝ) :
    (∀ ε δ : ℝ, WinnerDP G n hn ε δ → ε < threshold → cutoff < δ) ↔
      (∀ ε : ℝ, WinnerDP G n hn ε cutoff → threshold ≤ ε) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  constructor
  · intro h ε hdp
    exact le_of_not_gt (fun hlt => (lt_irrefl cutoff) (h ε cutoff hdp hlt))
  · intro h ε δ hdp hlt
    by_contra! hδ
    have hcut : WinnerDP G n hn ε cutoff := by
      refine ⟨hdp.1, hdp.2.1.trans hδ, ?_⟩
      intro σ τ hadj S
      exact (hdp.2.2 σ τ hadj S).trans (add_le_add le_rfl hδ)
    exact (not_lt_of_ge (h ε hcut)) hlt

def TightBoundsBelowThree : Prop :=
  0 < paperGap ∧ paperGap ≤ 2 ∧
    SimultaneousUpperBound.{v} ∧ SensitivityLowerBound.{v} ∧ PrivacyLowerBound.{v}

def generalPrivacyRate (m n : ℕ) (δ : ℝ) : ℝ :=
  (1 + Real.log (m : ℝ) + max 0 (Real.log (1 / ((n : ℝ) * δ)))) / (n : ℝ)

def FixedDeltaSimultaneousUpperBound : Prop :=
  ∃ (A B : ℝ) (N : ℕ), 0 < A ∧ 0 < B ∧ 2 ≤ N ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ F : OrdinalRule.{v},
      ∀ (C : Type v) [Fintype C] [Nonempty C],
        HasDistortionAtMost (F C) (3 - paperGap) ∧
        ∀ (V : Type) [Fintype V] [Nonempty V],
          let n := Fintype.card V
          let r := generalPrivacyRate (Fintype.card C) n δ
          (∀ hn : 2 ≤ n, DeletionSensitivityAtMost (F C) V hn (A * r)) ∧
          (N ≤ n → ApproxDifferentiallyPrivate (RuleFamily.fixed (V := V) (F C)) (B * r) δ)

def TwoCandidateAverageLowerBound : Prop :=
  ∀ F : RuleFamily.{0, 0} Bool, DeterministicSensitivity.HasFiniteDistortion F →
    ∀ (n : ℕ) (hn : 2 ≤ n),
      ENNReal.ofReal (1 / ((n : ℝ) - 1)) ≤ Sensitivity.averageSensitivity F n hn

end

end MetricVoting.Proposed


