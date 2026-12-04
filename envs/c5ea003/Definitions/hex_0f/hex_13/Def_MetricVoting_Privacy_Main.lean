-- Prove2me | Definitions.hex_0f.hex_13.Def_MetricVoting_Privacy_Main
-- name    : MetricVoting_Privacy_Main
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:41:16.120913+00:00
-- url     : https://prove2.me/theorems/0f13b96d-6463-5f91-8b42-b7e8f970345f
-- title:
--   Approximate privacy of the biased-metric Gibbs rule
-- statement:
--   This module formalizes the conditional first stage of
--   `thm:gibbs-privacy`.  The uniformly good-list theorem and the biased-metric
--   characterization remain explicit theorem inputs; no axiom is introduced.
--   Privacy is for the released candidate under one-voter replacement.

import Definitions.hex_fb.hex_3c.Def_MetricVoting_BiasedMetric_LocalStability
import Definitions.hex_18.hex_70.Def_MetricVoting_Gibbs_BoundedRandomness
import Definitions.hex_5e.hex_5a.Def_MetricVoting_Gibbs_PrivacyComparison
import Definitions.hex_cb.hex_3f.Def_MetricVoting_Privacy_Postprocessing
import Definitions.hex_65.hex_50.Def_MetricVoting_Sensitivity_Main
import Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy

/-!
# Approximate privacy of the biased-metric Gibbs rule

This module formalizes the conditional first stage of
`thm:gibbs-privacy`.  The uniformly good-list theorem and the biased-metric
characterization remain explicit theorem inputs; no axiom is introduced.
Privacy is for the released candidate under one-voter replacement.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal

noncomputable section

universe u v

namespace BiasedMetric

/-- The explicit local-change coefficient is monotone on nonnegative
energies. -/
theorem ratioChangeCoefficient_mono_nonnegative (K : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ratioChangeCoefficient K s ≤ ratioChangeCoefficient K t := by
  have hfirst : s + 1 ≤ t + 1 := by linarith
  have hsecond : (K : ℝ) * s + 1 ≤ (K : ℝ) * t + 1 := by
    simpa [add_comm] using
      (add_le_add_right (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg K)) 1)
  have hssecond : 0 ≤ (K : ℝ) * s + 1 := by positivity
  have htfirst : 0 ≤ t + 1 := by linarith
  unfold ratioChangeCoefficient
  have hprod := mul_le_mul hfirst hsecond hssecond htfirst
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 4 by norm_num)

end BiasedMetric

namespace Gibbs

/-- The exact multiplicative privacy exponent in `thm:gibbs-privacy`. -/
def listPrivacyEpsilon (K m n : ℕ) (γ uParam : ℝ) : ℝ :=
  (16 / γ) *
    BiasedMetric.ratioChangeCoefficient K (1 - γ / 2) *
      (K * Real.log m + uParam + 1) / n

/-- The sample-size threshold in `thm:gibbs-privacy`. -/
def listPrivacySizeThreshold (K : ℕ) (γ : ℝ) : ℝ :=
  (8 / γ) * BiasedMetric.ratioChangeCoefficient K (1 - γ / 2)

/-- The manuscript choice `u_δ = max {1, log (1/δ)}`. -/
def deltaTemperatureParameter (δ : ℝ) : ℝ :=
  max 1 (Real.log (1 / δ))

theorem one_le_deltaTemperatureParameter (δ : ℝ) :
    1 ≤ deltaTemperatureParameter δ := by
  exact le_max_left _ _

theorem exp_neg_deltaTemperatureParameter_le
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-deltaTemperatureParameter δ) ≤ δ := by
  calc
    Real.exp (-deltaTemperatureParameter δ) ≤
        Real.exp (-Real.log (1 / δ)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (le_max_right _ _)
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1)]
      field_simp

/-- The exact rate-algebra inequality for
`u_δ = max {1, log (1/δ)}` displayed in the final privacy specialization. -/
theorem deltaTemperatureParameter_listRate_le
    (K m : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    K * Real.log m + deltaTemperatureParameter δ + 1 ≤
      (K + 2) * (Real.log m + Real.log (1 / δ) + 1) := by
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg _
  have honeDiv : 1 ≤ 1 / δ := (one_le_div hδ.1).2 hδ.2.le
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg honeDiv
  have hu : deltaTemperatureParameter δ ≤ Real.log (1 / δ) + 1 := by
    apply max_le
    · linarith
    · linarith
  calc
    K * Real.log m + deltaTemperatureParameter δ + 1 ≤
        K * Real.log m + (Real.log (1 / δ) + 1) + 1 := by linarith
    _ ≤ (K + 2) * (Real.log m + Real.log (1 / δ) + 1) := by
      have hrest : 0 ≤
          (K : ℝ) * Real.log (1 / δ) + K * 1 +
            2 * Real.log m + Real.log (1 / δ) := by positivity
      nlinarith

/-- The exact `Q_δ` epsilon-rate comparison in the final instantiation,
before the absolute constants are renamed to `C`. -/
theorem listPrivacyEpsilon_delta_rate_le
    (K m n : ℕ) (ε δ : ℝ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 2) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    listPrivacyEpsilon K m n (ε / 2) (deltaTemperatureParameter δ) ≤
      ((32 * (K + 2) / ε) *
        BiasedMetric.ratioChangeCoefficient K (1 - ε / 4)) *
          ((Real.log m + Real.log (1 / δ) + 1) / n) := by
  let a : ℝ := BiasedMetric.ratioChangeCoefficient K (1 - ε / 4)
  let T : ℝ := K * Real.log m + deltaTemperatureParameter δ + 1
  let R : ℝ := Real.log m + Real.log (1 / δ) + 1
  have hD : 0 ≤ 1 - ε / 4 := by linarith [hε.2]
  have ha : 0 ≤ a := by
    exact BiasedMetric.ratioChangeCoefficient_nonnegative K hD
  have hcoef : 0 ≤ (32 / ε) * a :=
    mul_nonneg (div_nonneg (by norm_num) hε.1.le) ha
  have hrate : T ≤ (K + 2) * R := by
    simpa [T, R] using deltaTemperatureParameter_listRate_le K m δ hδ
  have hmul : (32 / ε) * a * T ≤
      (32 / ε) * a * ((K + 2) * R) :=
    mul_le_mul_of_nonneg_left hrate hcoef
  have hdiv : (32 / ε) * a * T / (n : ℝ) ≤
      ((32 / ε) * a * ((K + 2) * R)) / (n : ℝ) :=
    div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
  calc
    listPrivacyEpsilon K m n (ε / 2) (deltaTemperatureParameter δ) =
        (32 / ε) * a * T / (n : ℝ) := by
      dsimp [a, T]
      unfold listPrivacyEpsilon
      congr 1
      · field_simp [hε.1.ne']
        ring_nf
    _ ≤ ((32 / ε) * a * ((K + 2) * R)) / (n : ℝ) := hdiv
    _ = ((32 * (K + 2) / ε) *
          BiasedMetric.ratioChangeCoefficient K (1 - ε / 4)) *
            (R / (n : ℝ)) := by
      dsimp [a]
      ring
    _ = ((32 * (K + 2) / ε) *
          BiasedMetric.ratioChangeCoefficient K (1 - ε / 4)) *
            ((Real.log m + Real.log (1 / δ) + 1) / n) := by rfl

theorem listPrivacyEpsilon_nonnegative
    (K m n : ℕ) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 ≤ uParam) :
    0 ≤ listPrivacyEpsilon K m n γ uParam := by
  unfold listPrivacyEpsilon
  have hD : 0 ≤ 1 - γ / 2 := by
    linarith [hγ.2]
  have ha : 0 ≤ BiasedMetric.ratioChangeCoefficient K (1 - γ / 2) :=
    BiasedMetric.ratioChangeCoefficient_nonnegative K hD
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg _
  have hrate : 0 ≤ (K : ℝ) * Real.log (m : ℝ) + uParam + 1 := by positivity
  have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h16 : 0 ≤ 16 / γ := div_nonneg (by norm_num) hγ.1.le
  exact div_nonneg (mul_nonneg (mul_nonneg h16 ha) hrate) hnreal

/-- Monotonicity of the explicit denominator floor used on the privacy
low-energy set.  This is the inequality between the two `\underline R`
terms in the manuscript display. -/
theorem privacyDenominatorFloor_mono
    (K : ℕ) {e D : ℝ} (he0 : 0 ≤ e) (heD : e ≤ D) :
    1 / (2 * ((K : ℝ) * D + 1)) ≤
      1 / (2 * ((K : ℝ) * e + 1)) := by
  have heDen : 0 < 2 * ((K : ℝ) * e + 1) := by positivity
  have hden : 2 * ((K : ℝ) * e + 1) ≤
      2 * ((K : ℝ) * D + 1) := by
    have := mul_le_mul_of_nonneg_left heD (Nat.cast_nonneg K)
    nlinarith
  exact one_div_le_one_div_of_le heDen hden

/-- The manuscript sample-size assumption implies the local smallness
condition at every energy at most `1 - γ / 2`. -/
theorem replacement_smallness_of_privacy_size
    {V : Type u} [Fintype V] [Nonempty V]
    (K : ℕ) (γ e : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (he0 : 0 ≤ e) (heD : e ≤ 1 - γ / 2)
    (hsize : listPrivacySizeThreshold K γ ≤ (Fintype.card V : ℝ)) :
    1 / (Fintype.card V : ℝ) ≤
      1 / (4 * ((K : ℝ) * e + 1)) := by
  let D : ℝ := 1 - γ / 2
  have hD0 : 0 ≤ D := by dsimp [D]; linarith [hγ.2]
  have hKD : 0 ≤ (K : ℝ) * D + 1 := by positivity
  have hke : 0 < 4 * ((K : ℝ) * e + 1) := by positivity
  have hlocal : 4 * ((K : ℝ) * e + 1) ≤
      4 * ((K : ℝ) * D + 1) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hscaled := mul_le_mul_of_nonneg_left heD (Nat.cast_nonneg K)
    dsimp [D]
    linarith
  have hcoef : 4 ≤ (8 / γ) * 4 * (D + 1) := by
    have hraw : 4 * γ ≤ 8 * 4 * (D + 1) := by
      nlinarith [hγ.1, hγ.2, hD0]
    have hdiv : 4 ≤ (8 * 4 * (D + 1)) / γ :=
      (le_div_iff₀ hγ.1).2 hraw
    convert hdiv using 1
    ring
  have hthreshold : 4 * ((K : ℝ) * D + 1) ≤
      listPrivacySizeThreshold K γ := by
    unfold listPrivacySizeThreshold
    change 4 * ((K : ℝ) * D + 1) ≤
      (8 / γ) * BiasedMetric.ratioChangeCoefficient K D
    rw [BiasedMetric.ratioChangeCoefficient]
    calc
      4 * ((K : ℝ) * D + 1) ≤
          ((8 / γ) * 4 * (D + 1)) * ((K : ℝ) * D + 1) :=
        mul_le_mul_of_nonneg_right hcoef hKD
      _ = (8 / γ) * (4 * (D + 1) * ((K : ℝ) * D + 1)) := by ring
  exact one_div_le_one_div_of_le hke (hlocal.trans (hthreshold.trans hsize))

/-- The complete sample-size/smallness chain displayed in the proof of
`thm:gibbs-privacy`.  Here `e` is the low energy `Λ(L)`,
`D = 1 - γ/2`, and `a = A_K(D)`. -/
theorem replacement_privacy_smallness_displayChain
    {V : Type u} [Fintype V] [Nonempty V]
    (K : ℕ) (γ e : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (he0 : 0 ≤ e) (heD : e ≤ 1 - γ / 2)
    (hsize : listPrivacySizeThreshold K γ ≤ (Fintype.card V : ℝ)) :
    let D : ℝ := 1 - γ / 2
    let a : ℝ := BiasedMetric.ratioChangeCoefficient K D
    1 / (Fintype.card V : ℝ) ≤ γ / (8 * a) ∧
      γ / (8 * a) ≤ 1 / (4 * ((K : ℝ) * D + 1)) ∧
      1 / (4 * ((K : ℝ) * D + 1)) =
        (1 / (2 * ((K : ℝ) * D + 1))) / 2 ∧
      (1 / (2 * ((K : ℝ) * D + 1))) / 2 ≤
        (1 / (2 * ((K : ℝ) * e + 1))) / 2 := by
  dsimp only
  let D : ℝ := 1 - γ / 2
  let a : ℝ := BiasedMetric.ratioChangeCoefficient K D
  have hD0 : 0 ≤ D := by dsimp [D]; linarith [hγ.2]
  have ha : 0 < a := by
    dsimp [a]
    rw [BiasedMetric.ratioChangeCoefficient]
    positivity
  have hn : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hthreshold : (8 / γ) * a ≤ (Fintype.card V : ℝ) := by
    simpa [listPrivacySizeThreshold, D, a] using hsize
  have hraw : 8 * a ≤ γ * (Fintype.card V : ℝ) := by
    calc
      8 * a = γ * ((8 / γ) * a) := by
        field_simp [hγ.1.ne']
      _ ≤ γ * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left hthreshold hγ.1.le
  have hfirst : 1 / (Fintype.card V : ℝ) ≤ γ / (8 * a) := by
    apply (div_le_div_iff₀ hn (mul_pos (by norm_num) ha)).2
    nlinarith
  have hKD : 0 < 4 * ((K : ℝ) * D + 1) := by positivity
  have hsecond : γ / (8 * a) ≤
      1 / (4 * ((K : ℝ) * D + 1)) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) ha) hKD).2
    dsimp [a]
    rw [BiasedMetric.ratioChangeCoefficient]
    have hKD0 : 0 ≤ (K : ℝ) * D + 1 := by positivity
    nlinarith [hγ.2]
  have heq : 1 / (4 * ((K : ℝ) * D + 1)) =
      (1 / (2 * ((K : ℝ) * D + 1))) / 2 := by
    field_simp
    ring
  have hfloor := privacyDenominatorFloor_mono K he0 (by simpa [D] using heD)
  have hlast : (1 / (2 * ((K : ℝ) * D + 1))) / 2 ≤
      (1 / (2 * ((K : ℝ) * e + 1))) / 2 :=
    div_le_div_of_nonneg_right hfloor (by norm_num)
  exact ⟨hfirst, hsecond, heq, hlast⟩

/-- Under the sample-size condition, the privacy likelihood-ratio parameter
is at most `K log m + u + 1`. -/
theorem privacyTheta_le_listRate
    {C : Type v} [Fintype C] [Nonempty C]
    (K n : ℕ) (γ uParam : ℝ) (hu : 1 ≤ uParam) (hn : 0 < n)
    (hsize : listPrivacySizeThreshold K γ ≤ (n : ℝ)) :
    privacyTheta
        (listInverseTemperature K (Fintype.card C) γ uParam)
        (BiasedMetric.ratioChangeCoefficient K (1 - γ / 2))
        (1 / n) ≤
      K * Real.log (Fintype.card C) + uParam + 1 := by
  let T : ℝ := K * Real.log (Fintype.card C) + uParam + 1
  let q : ℝ := listPrivacySizeThreshold K γ / n
  have hT0 : 0 ≤ T := by
    have hlog : 0 ≤ Real.log (Fintype.card C) := Real.log_natCast_nonneg _
    dsimp [T]
    positivity
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : q ≤ 1 := by
    dsimp [q]
    exact (div_le_one hnreal).2 hsize
  have hid :
      privacyTheta
          (listInverseTemperature K (Fintype.card C) γ uParam)
          (BiasedMetric.ratioChangeCoefficient K (1 - γ / 2))
          (1 / n) = T * q := by
    dsimp [T, q]
    unfold privacyTheta listInverseTemperature listPrivacySizeThreshold
    ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_left hq hT0).trans_eq (mul_one T)

/-- The three exact identities for the privacy tail parameter `κ` displayed
in the proof: list cardinality, the gap `D-B = γ/2`, and the manuscript
temperature `η γ/2 = 4T`. -/
theorem listPrivacyKappa_exactIdentities
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (γ uParam : ℝ) (hγ : 0 < γ) :
    let η := listInverseTemperature K (Fintype.card C) γ uParam
    let B : ℝ := 1 - γ
    let D : ℝ := 1 - γ / 2
    let T : ℝ := K * Real.log (Fintype.card C) + uParam + 1
    privacyKappa (KList K C) η D B =
        (Fintype.card (KList K C) : ℝ) * Real.exp (-η * (D - B)) ∧
      (Fintype.card (KList K C) : ℝ) * Real.exp (-η * (D - B)) =
        (Fintype.card C : ℝ) ^ K * Real.exp (-η * γ / 2) ∧
      (Fintype.card C : ℝ) ^ K * Real.exp (-η * γ / 2) =
        (Fintype.card C : ℝ) ^ K * Real.exp (-4 * T) := by
  dsimp only
  let η := listInverseTemperature K (Fintype.card C) γ uParam
  let B : ℝ := 1 - γ
  let D : ℝ := 1 - γ / 2
  let T : ℝ := K * Real.log (Fintype.card C) + uParam + 1
  have hcard : (Fintype.card (KList K C) : ℝ) =
      (Fintype.card C : ℝ) ^ K := by
    simp [Nat.cast_pow]
  have hgap : D - B = γ / 2 := by
    dsimp [D, B]
    ring
  have htemperature : -η * γ / 2 = -4 * T := by
    dsimp [η, T]
    unfold listInverseTemperature
    field_simp [hγ.ne']
    ring
  refine ⟨rfl, ?_, ?_⟩
  · rw [hcard, hgap]
    congr 2
    ring
  · rw [htemperature]

/-- The crude list-state tail in the Gibbs privacy comparison is at most
`exp (-u)` at the manuscript temperature. -/
theorem listPrivacyTail_le
    {C : Type v} [Fintype C] [Nonempty C]
    (K n : ℕ) (γ uParam : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hu : 1 ≤ uParam) (hn : 0 < n)
    (hsize : listPrivacySizeThreshold K γ ≤ (n : ℝ)) :
    let η := listInverseTemperature K (Fintype.card C) γ uParam
    let B := 1 - γ
    let D := 1 - γ / 2
    let a := BiasedMetric.ratioChangeCoefficient K D
    (1 + Real.exp (privacyTheta η a (1 / n))) *
        privacyKappa (KList K C) η D B ≤ Real.exp (-uParam) := by
  dsimp only
  let T : ℝ := K * Real.log (Fintype.card C) + uParam + 1
  let η : ℝ := listInverseTemperature K (Fintype.card C) γ uParam
  let B : ℝ := 1 - γ
  let D : ℝ := 1 - γ / 2
  let a : ℝ := BiasedMetric.ratioChangeCoefficient K D
  let θ : ℝ := privacyTheta η a (1 / n)
  have hθT : θ ≤ T := by
    simpa [θ, η, a, D, T] using
      privacyTheta_le_listRate (C := C) K n γ uParam hu hn hsize
  have hlog : 0 ≤ Real.log (Fintype.card C) := Real.log_natCast_nonneg _
  have hcardpos : (0 : ℝ) < Fintype.card (KList K C) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (KList K C))
  have hcardexp : (Fintype.card (KList K C) : ℝ) =
      Real.exp (K * Real.log (Fintype.card C)) := by
    calc
      (Fintype.card (KList K C) : ℝ) =
          Real.exp (Real.log (Fintype.card (KList K C))) :=
        (Real.exp_log hcardpos).symm
      _ = Real.exp (K * Real.log (Fintype.card C)) := by
        rw [log_card_kList]
  have hgap : η * (D - B) = 4 * T := by
    dsimp [η, D, B, T]
    unfold listInverseTemperature
    field_simp [ne_of_gt hγ.1]
    ring
  have hkappa : privacyKappa (KList K C) η D B =
      Real.exp (K * Real.log (Fintype.card C) - 4 * T) := by
    have hneggap : -η * (D - B) = -(4 * T) := by
      calc
        -η * (D - B) = -(η * (D - B)) := by ring
        _ = -(4 * T) := by rw [hgap]
    rw [privacyKappa, hcardexp]
    rw [hneggap]
    rw [← Real.exp_add]
    congr 1
  have hexpθ : Real.exp θ ≤ Real.exp T :=
    Real.exp_le_exp.mpr hθT
  have hfirst :
      K * Real.log (Fintype.card C) - 4 * T ≤ -3 * uParam - 3 := by
    dsimp [T]
    nlinarith
  have hsecond :
      K * Real.log (Fintype.card C) - 3 * T ≤ -3 * uParam - 3 := by
    dsimp [T]
    nlinarith
  have htwo : 2 ≤ Real.exp (2 * uParam + 3) := by
    have hlinear : 2 ≤ (2 * uParam + 3) + 1 := by linarith
    exact hlinear.trans (Real.add_one_le_exp (2 * uParam + 3))
  change (1 + Real.exp θ) * privacyKappa (KList K C) η D B ≤ _
  rw [hkappa]
  calc
    (1 + Real.exp θ) *
        Real.exp (K * Real.log (Fintype.card C) - 4 * T) ≤
        (1 + Real.exp T) *
          Real.exp (K * Real.log (Fintype.card C) - 4 * T) :=
      mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hexpθ)
        (Real.exp_pos _).le
    _ = Real.exp (K * Real.log (Fintype.card C) - 4 * T) +
        Real.exp (K * Real.log (Fintype.card C) - 3 * T) := by
      rw [add_mul, one_mul, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-3 * uParam - 3) + Real.exp (-3 * uParam - 3) :=
      add_le_add (Real.exp_le_exp.mpr hfirst) (Real.exp_le_exp.mpr hsecond)
    _ = 2 * Real.exp (-3 * uParam - 3) := by ring
    _ ≤ Real.exp (2 * uParam + 3) * Real.exp (-3 * uParam - 3) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = Real.exp (-uParam) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- On the low-energy union used in the privacy proof, replacement of one
ranking changes every list energy by at most
`A_K(1 - γ/2) / n`. -/
theorem listEnergy_replacement_drift_on_privacy_sublevel
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    {σ τ : Profile V C} (K : ℕ) (hK : 0 < K)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hadj : Profile.ReplacementAdjacent σ τ)
    (hsize : listPrivacySizeThreshold K γ ≤ (Fintype.card V : ℝ)) :
    let E := listEnergy σ K hK
    let E' := listEnergy τ K hK
    let D := 1 - γ / 2
    let a := BiasedMetric.ratioChangeCoefficient K D
    ∀ L, min (E L) (E' L) ≤ ENNReal.ofReal D →
      E L ≠ ⊤ ∧ E' L ≠ ⊤ ∧
        |(E L).toReal - (E' L).toReal| ≤
          a * (1 / (Fintype.card V : ℝ)) := by
  dsimp only
  let E := listEnergy σ K hK
  let E' := listEnergy τ K hK
  let D : ℝ := 1 - γ / 2
  let a : ℝ := BiasedMetric.ratioChangeCoefficient K D
  have hK1 : 1 ≤ K := hK
  have hD0 : 0 ≤ D := by dsimp [D]; linarith [hγ.2]
  have hn0 : 0 ≤ 1 / (Fintype.card V : ℝ) := by positivity
  intro L hmin
  rcases (min_le_iff.mp hmin) with hσ | hτ
  · obtain ⟨hσfinite, hσD⟩ :=
      (ennreal_le_ofReal_iff_finite_toReal_le (E L) D hD0).1 hσ
    have hsmall := replacement_smallness_of_privacy_size
      (V := V) K γ (E L).toReal hγ ENNReal.toReal_nonneg hσD hsize
    have hchange := BiasedMetric.localProfileRatioChange_replacement
      L hK1 hadj (by simpa [E, listEnergy] using hσfinite)
        (by simpa [E, listEnergy] using hsmall)
    have hcoef : BiasedMetric.ratioChangeCoefficient K (E L).toReal ≤ a := by
      dsimp [a]
      exact BiasedMetric.ratioChangeCoefficient_mono_nonnegative
        K ENNReal.toReal_nonneg (by simpa [D] using hσD)
    refine ⟨hσfinite, ?_, ?_⟩
    · simpa [E', listEnergy] using hchange.1
    · calc
        |(E L).toReal - (E' L).toReal| =
            |(E' L).toReal - (E L).toReal| := abs_sub_comm _ _
        _ ≤ BiasedMetric.ratioChangeCoefficient K (E L).toReal /
              (Fintype.card V : ℝ) := by
          simpa [E, E', listEnergy] using hchange.2
        _ ≤ a * (1 / (Fintype.card V : ℝ)) := by
          simpa [div_eq_mul_inv] using
            mul_le_mul_of_nonneg_right hcoef hn0
  · obtain ⟨hτfinite, hτD⟩ :=
      (ennreal_le_ofReal_iff_finite_toReal_le (E' L) D hD0).1 hτ
    have hsmall := replacement_smallness_of_privacy_size
      (V := V) K γ (E' L).toReal hγ ENNReal.toReal_nonneg hτD hsize
    have hchange := BiasedMetric.localProfileRatioChange_replacement_symmetric
      L hK1 hadj (by simpa [E', listEnergy] using hτfinite)
        (by simpa [E', listEnergy] using hsmall)
    have hcoef : BiasedMetric.ratioChangeCoefficient K (E' L).toReal ≤ a := by
      dsimp [a]
      exact BiasedMetric.ratioChangeCoefficient_mono_nonnegative
        K ENNReal.toReal_nonneg (by simpa [D] using hτD)
    refine ⟨?_, hτfinite, ?_⟩
    · simpa [E, listEnergy] using hchange.1
    · calc
        |(E L).toReal - (E' L).toReal| ≤
            BiasedMetric.ratioChangeCoefficient K (E' L).toReal /
              (Fintype.card V : ℝ) := by
          simpa [E, E', listEnergy, abs_sub_comm] using hchange.2
        _ ≤ a * (1 / (Fintype.card V : ℝ)) := by
          simpa [div_eq_mul_inv] using
            mul_le_mul_of_nonneg_right hcoef hn0

/-- One replacement-neighbor comparison for the released winner of the
manuscript Gibbs rule.  This is the event-wise core of
`thm:gibbs-privacy`. -/
theorem releasedWinner_biasedMetricGibbsOutcome_replacement_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype C] [Nonempty C]
    {σ τ : Profile V C} (K : ℕ) (hK : 0 < K)
    (γ uParam : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgoodσ : GoodListAt σ K hK γ) (hgoodτ : GoodListAt τ K hK γ)
    (hadj : Profile.ReplacementAdjacent σ τ)
    (hsize : listPrivacySizeThreshold K γ ≤ (Fintype.card V : ℝ))
    (S : Set C) :
    releasedWinnerProbability
        (biasedMetricGibbsOutcome σ K hK γ uParam hgoodσ) S ≤
      Real.exp
          (listPrivacyEpsilon K (Fintype.card C) (Fintype.card V) γ uParam) *
        releasedWinnerProbability
          (biasedMetricGibbsOutcome τ K hK γ uParam hgoodτ) S +
        Real.exp (-uParam) := by
  let E := listEnergy σ K hK
  let E' := listEnergy τ K hK
  let η := listInverseTemperature K (Fintype.card C) γ uParam
  let B : ℝ := 1 - γ
  let D : ℝ := 1 - γ / 2
  let a : ℝ := BiasedMetric.ratioChangeCoefficient K D
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hη : 1 ≤ η := by
    dsimp [η]
    exact one_le_listInverseTemperature K γ uParam hγ hu
  have hB0 : 0 ≤ B := by dsimp [B]; linarith [hγ.2]
  have hDB : B < D := by dsimp [B, D]; linarith [hγ.1]
  have hEB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ B := by
    simpa [E, B, listEnergy] using hgoodσ
  have hE'B : ∃ L, E' L ≠ ⊤ ∧ (E' L).toReal ≤ B := by
    simpa [E', B, listEnergy] using hgoodτ
  have hlocal : ∀ L, min (E L) (E' L) ≤ ENNReal.ofReal D →
      E L ≠ ⊤ ∧ E' L ≠ ⊤ ∧
        |(E L).toReal - (E' L).toReal| ≤
          a * (1 / (Fintype.card V : ℝ)) := by
    simpa [E, E', D, a] using
      listEnergy_replacement_drift_on_privacy_sublevel
        (σ := σ) (τ := τ) K hK γ hγ hadj hsize
  have htail :
      (1 + Real.exp (privacyTheta η a (1 / (Fintype.card V : ℝ)))) *
          privacyKappa (KList K C) η D B ≤ Real.exp (-uParam) := by
    simpa [η, B, D, a] using
      listPrivacyTail_le (C := C) K (Fintype.card V) γ uParam
        hγ hu hn hsize
  have hepsilon :
      2 * privacyTheta η a (1 / (Fintype.card V : ℝ)) =
        listPrivacyEpsilon K (Fintype.card C) (Fintype.card V) γ uParam := by
    dsimp [η, a, D]
    unfold privacyTheta listInverseTemperature listPrivacyEpsilon
    ring
  let hEfinite := finiteStateOfEnergyBound E B hEB
  let hE'finite := finiteStateOfEnergyBound E' B hE'B
  have hlistCompare : ∀ A : Set (KList K C),
      Lottery.eventProbability (distribution η E hEfinite) A ≤
        Real.exp
            (listPrivacyEpsilon K (Fintype.card C) (Fintype.card V) γ uParam) *
          Lottery.eventProbability (distribution η E' hE'finite) A +
          Real.exp (-uParam) := by
    intro A
    have hcomparison := gibbs_privacy_comparison
      η B D a (1 / (Fintype.card V : ℝ)) E E'
        hη hB0 hDB hEB hE'B hlocal A
    rw [setProbability_eq_eventProbability_distribution,
      setProbability_eq_eventProbability_distribution] at hcomparison
    rw [← hepsilon]
    exact hcomparison.1.trans
      (add_le_add (le_refl
        (Real.exp (2 * privacyTheta η a (1 / (Fintype.card V : ℝ))) *
          Lottery.eventProbability (distribution η E' hE'finite) A)) htail)
  have hpost := Lottery.eventProbability_kernelMixture_le
    (distribution η E hEfinite) (distribution η E' hE'finite)
      (fun L : KList K C ↦ L.toLottery hK)
      (Real.exp
        (listPrivacyEpsilon K (Fintype.card C) (Fintype.card V) γ uParam))
      (Real.exp (-uParam)) hlistCompare S
  simpa [releasedWinnerProbability, biasedMetricGibbsOutcome,
    listCandidateLottery, inducedLottery, E, E', η] using hpost

/-- Size-fixed released-winner approximate DP conclusion of
`thm:gibbs-privacy`. -/
theorem approximateDifferentialPrivacy_biasedMetricGibbsFamily
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 0 < K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K hK γ)
    (n : ℕ) (hn : 0 < n)
    (hsize : listPrivacySizeThreshold K γ ≤ (n : ℝ)) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ApproxDifferentiallyPrivate
      (RuleFamily.fixed (V := Fin n)
        (biasedMetricGibbsFamily C K hK γ uParam hgood))
      (listPrivacyEpsilon K (Fintype.card C) n γ uParam)
      (Real.exp (-uParam)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨listPrivacyEpsilon_nonnegative K (Fintype.card C) n γ uParam
      hγ (by linarith), (Real.exp_pos _).le, ?_⟩
  intro σ τ hadj S
  simpa [RuleFamily.fixed, biasedMetricGibbsFamily] using
    releasedWinner_biasedMetricGibbsOutcome_replacement_le
      K hK γ uParam hγ hu (hgood σ) (hgood τ) hadj (by simpa using hsize) S

/-- Conditional first-stage form of `thm:gibbs-privacy`, bundling its exact
distortion and released-winner privacy conclusions.  The two cited inputs are
ordinary theorem arguments. -/
theorem biasedMetricGibbs_distortion_and_approximatePrivacy
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 0 < K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K hK γ)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n : ℕ) (hn : 0 < n)
    (hsize : listPrivacySizeThreshold K γ ≤ (n : ℝ)) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let F := biasedMetricGibbsFamily C K hK γ uParam hgood
    ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
        ENNReal.ofReal (3 - 7 * γ / 4) ∧
      ApproxDifferentiallyPrivate
        (RuleFamily.fixed (V := Fin n) F)
        (listPrivacyEpsilon K (Fintype.card C) n γ uParam)
        (Real.exp (-uParam)) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  dsimp only
  constructor
  · exact ruleDistortion_biasedMetricGibbsFamily_le
      K hK γ uParam hγ hu hgood hchar
  · exact approximateDifferentialPrivacy_biasedMetricGibbsFamily
      K hK γ uParam hγ hu hgood n hn hsize

/-- The `Q_δ` specialization of the released-winner privacy theorem. -/
theorem approximateDifferentialPrivacy_biasedMetricGibbsFamily_delta
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 0 < K) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgood : UniformGoodListHypothesis.{0, v} C K hK γ)
    (n : ℕ) (hn : 0 < n)
    (hsize : listPrivacySizeThreshold K γ ≤ (n : ℝ)) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ApproxDifferentiallyPrivate
      (RuleFamily.fixed (V := Fin n)
        (biasedMetricGibbsFamily C K hK γ
          (deltaTemperatureParameter δ) hgood))
      (listPrivacyEpsilon K (Fintype.card C) n γ
        (deltaTemperatureParameter δ)) δ := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbase := approximateDifferentialPrivacy_biasedMetricGibbsFamily
    K hK γ (deltaTemperatureParameter δ) hγ
      (one_le_deltaTemperatureParameter δ) hgood n hn hsize
  refine ⟨hbase.1, hδ.1.le, ?_⟩
  intro σ τ hadj S
  exact (hbase.2.2 σ τ hadj S).trans
    (add_le_add (le_refl _) (exp_neg_deltaTemperatureParameter_le δ hδ))

/-- The same `Q_δ` rule inherits the exact worst-case sensitivity expression
from `thm:gibbs-over-lists`; this is the paper's prose/Table 1 consequence. -/
theorem worstCaseSensitivity_biasedMetricGibbsFamily_delta_le
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (_hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hgood : UniformGoodListHypothesis.{0, v} C K
      (Nat.zero_lt_of_lt hK) γ)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n : ℕ) (hn : 2 ≤ n) :
    Sensitivity.worstCaseSensitivity
        (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
          γ (deltaTemperatureParameter δ) hgood) n hn ≤
      ENNReal.ofReal
        (sensitivityConstant K γ *
          listSensitivityRate K (Fintype.card C)
            (deltaTemperatureParameter δ) / n) := by
  exact worstCaseSensitivity_biasedMetricGibbsFamily_le
    K hK γ (deltaTemperatureParameter δ) hγ
      (one_le_deltaTemperatureParameter δ) hgood hchar n hn

end Gibbs

end

end MetricVoting


