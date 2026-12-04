-- Prove2me | Definitions.hex_5e.hex_5a.Def_MetricVoting_Gibbs_PrivacyComparison
-- name    : MetricVoting_Gibbs_PrivacyComparison
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:45:44.194244+00:00
-- url     : https://prove2.me/theorems/5e5ad59d-0d89-5879-a586-a4cbea6500a6
-- title:
--   Comparing event probabilities of finite Gibbs distributions
-- statement:
--   This file formalizes `lem:gibbs-privacy-comparison`.  Energies are
--   `ENNReal`-valued, so infinite-energy states are represented explicitly and
--   receive zero Gibbs mass.  On the manuscript's low-energy set the hypotheses
--   state finiteness explicitly before comparing the real energy values.

import Definitions.hex_4a.hex_72.Def_MetricVoting_Gibbs_Variational

/-!
# Comparing event probabilities of finite Gibbs distributions

This file formalizes `lem:gibbs-privacy-comparison`.  Energies are
`ENNReal`-valued, so infinite-energy states are represented explicitly and
receive zero Gibbs mass.  On the manuscript's low-energy set the hypotheses
state finiteness explicitly before comparing the real energy values.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal
open Set

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Probability assigned by a Gibbs law to a finite event. -/
def finsetProbability (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (S : Finset Ω) : ℝ :=
  ∑ ω ∈ S, probability η E hfinite ω

/-- Probability assigned by a Gibbs law to an arbitrary event.  On a finite
state space this is the same finite sum as `finsetProbability`. -/
def setProbability (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (S : Set Ω) : ℝ := by
  classical
  exact ∑ ω : Ω, if ω ∈ S then probability η E hfinite ω else 0

/-- Turn an arbitrary event into the corresponding finite event. -/
def eventFinset (S : Set Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter fun ω ↦ ω ∈ S

/-- The states on which at least one of the two extended-real energies is at
most the real threshold `D`.  The finiteness clauses make this definition
equivalent to `min (E ω) (E' ω) ≤ ENNReal.ofReal D` when `0 ≤ D`. -/
def privacyLowStates (E E' : Ω → ENNReal) (D : ℝ) : Finset Ω := by
  classical
  exact Finset.univ.filter fun ω ↦
    (E ω ≠ ⊤ ∧ (E ω).toReal ≤ D) ∨
      (E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ D)

/-- Complement of `privacyLowStates` in the finite state space. -/
def privacyHighStates (E E' : Ω → ENNReal) (D : ℝ) : Finset Ω := by
  classical
  exact Finset.univ \ privacyLowStates E E' D

/-- Unnormalised real Gibbs mass of a finite set of states. -/
def unnormalizedMass (η : ℝ) (E : Ω → ENNReal) (S : Finset Ω) : ℝ :=
  ∑ ω ∈ S, (rawWeight η E ω).toReal

/-- The local likelihood-ratio parameter from the manuscript. -/
def privacyTheta (η a Δ : ℝ) : ℝ := η * a * Δ

/-- The crude finite-state Gibbs tail parameter from the manuscript. -/
def privacyKappa (Ω : Type*) [Fintype Ω] (η D B : ℝ) : ℝ :=
  (Fintype.card Ω : ℝ) * Real.exp (-η * (D - B))

@[simp]
theorem mem_privacyLowStates_iff (E E' : Ω → ENNReal) (D : ℝ) (ω : Ω) :
    ω ∈ privacyLowStates E E' D ↔
      (E ω ≠ ⊤ ∧ (E ω).toReal ≤ D) ∨
        (E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ D) := by
  classical
  simp [privacyLowStates]

theorem privacyLowStates_comm (E E' : Ω → ENNReal) (D : ℝ) :
    privacyLowStates E E' D = privacyLowStates E' E D := by
  classical
  ext ω
  simp only [mem_privacyLowStates_iff]
  tauto

theorem ennreal_le_ofReal_iff_finite_toReal_le (x : ENNReal) (D : ℝ)
    (hD : 0 ≤ D) :
    x ≤ ENNReal.ofReal D ↔ x ≠ ⊤ ∧ x.toReal ≤ D := by
  constructor
  · intro hx
    have hfinite : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
    exact ⟨hfinite, (ENNReal.le_ofReal_iff_toReal_le hfinite hD).1 hx⟩
  · rintro ⟨hfinite, hx⟩
    exact (ENNReal.le_ofReal_iff_toReal_le hfinite hD).2 hx

/-- The finite low-state definition is exactly the extended-real sublevel of
the pointwise minimum. -/
theorem mem_privacyLowStates_iff_min_le (E E' : Ω → ENNReal) (D : ℝ)
    (hD : 0 ≤ D) (ω : Ω) :
    ω ∈ privacyLowStates E E' D ↔
      min (E ω) (E' ω) ≤ ENNReal.ofReal D := by
  rw [min_le_iff]
  simp only [mem_privacyLowStates_iff,
    ennreal_le_ofReal_iff_finite_toReal_le _ D hD]

theorem setProbability_eq_finsetProbability (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (S : Set Ω) :
    setProbability η E hfinite S =
      finsetProbability η E hfinite (eventFinset S) := by
  classical
  simp only [setProbability, finsetProbability, eventFinset, Finset.sum_filter]

@[simp]
theorem mem_privacyHighStates_iff (E E' : Ω → ENNReal) (D : ℝ) (ω : Ω) :
    ω ∈ privacyHighStates E E' D ↔ ω ∉ privacyLowStates E E' D := by
  classical
  simp [privacyHighStates]

theorem finsetProbability_nonneg (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (S : Finset Ω) :
    0 ≤ finsetProbability η E hfinite S := by
  unfold finsetProbability
  exact Finset.sum_nonneg fun ω _ ↦ probability_nonneg η E hfinite ω

theorem finsetProbability_mono (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) {S T : Finset Ω} (hST : S ⊆ T) :
    finsetProbability η E hfinite S ≤ finsetProbability η E hfinite T := by
  unfold finsetProbability
  exact Finset.sum_le_sum_of_subset_of_nonneg hST
    (fun ω _ _ ↦ probability_nonneg η E hfinite ω)

theorem finsetProbability_le_one (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (S : Finset Ω) :
    finsetProbability η E hfinite S ≤ 1 := by
  calc
    finsetProbability η E hfinite S ≤
        finsetProbability η E hfinite Finset.univ :=
      finsetProbability_mono η E hfinite (Finset.subset_univ S)
    _ = 1 := sum_probability_eq_one η E hfinite

@[simp]
theorem finsetProbability_univ (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) :
    finsetProbability η E hfinite Finset.univ = 1 := by
  exact sum_probability_eq_one η E hfinite

theorem finsetProbability_eq_unnormalizedMass_div (η : ℝ)
    (E : Ω → ENNReal) (hfinite : ∃ ω, E ω ≠ ⊤) (S : Finset Ω) :
    finsetProbability η E hfinite S =
      unnormalizedMass η E S / realPartition η E := by
  simp only [finsetProbability, probability_apply, unnormalizedMass,
    div_eq_mul_inv, Finset.sum_mul]

theorem sum_rawWeight_toReal_eq_realPartition (η : ℝ) (E : Ω → ENNReal) :
    (∑ ω : Ω, (rawWeight η E ω).toReal) = realPartition η E := by
  rw [realPartition, partition, ENNReal.toReal_sum]
  intro ω _
  exact rawWeight_ne_top η E ω

theorem realPartition_eq_low_add_complement (η D : ℝ)
    (E E' G : Ω → ENNReal) :
    realPartition η G =
      unnormalizedMass η G (privacyLowStates E E' D) +
        unnormalizedMass η G (privacyHighStates E E' D) := by
  classical
  let L := privacyLowStates E E' D
  let H := privacyHighStates E E' D
  have hH : H = Finset.univ \ L := by
    simp [H, L, privacyHighStates]
  have hsubset : L ⊆ (Finset.univ : Finset Ω) := Finset.subset_univ L
  have hunion : L ∪ H = Finset.univ := by
    rw [hH]
    exact Finset.union_sdiff_of_subset hsubset
  have hdisjoint : Disjoint L H := by
    rw [hH]
    exact Finset.disjoint_left.mpr fun ω hωL hωdiff ↦
      (Finset.mem_sdiff.mp hωdiff).2 hωL
  rw [← sum_rawWeight_toReal_eq_realPartition]
  rw [← hunion, Finset.sum_union hdisjoint]
  rfl

omit [Fintype Ω] in
/-- Multiplicative comparison of two finite Gibbs weights. -/
theorem rawWeight_toReal_le_exp_mul (η c : ℝ) (E E' : Ω → ENNReal) (ω : Ω)
    (hη : 0 ≤ η) (hE : E ω ≠ ⊤) (hE' : E' ω ≠ ⊤)
    (hdiff : |(E ω).toReal - (E' ω).toReal| ≤ c) :
    (rawWeight η E ω).toReal ≤
      Real.exp (η * c) * (rawWeight η E' ω).toReal := by
  have hdelta : (E' ω).toReal - (E ω).toReal ≤ c := by
    linarith [(abs_le.mp hdiff).1]
  have hscaled := mul_le_mul_of_nonneg_left hdelta hη
  rw [rawWeight_toReal, if_neg hE, rawWeight_toReal, if_neg hE']
  calc
    Real.exp (-η * (E ω).toReal) ≤
        Real.exp (η * c + (-η * (E' ω).toReal)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = Real.exp (η * c) * Real.exp (-η * (E' ω).toReal) :=
      Real.exp_add _ _

/-- Outside the low-energy set, every finite weight is bounded by the weight
at threshold `D`; infinite energies have weight zero. -/
theorem rawWeight_toReal_le_exp_neg_threshold_of_not_low (η D : ℝ)
    (E E' G : Ω → ENNReal) (ω : Ω) (hη : 0 ≤ η)
    (hG : G = E ∨ G = E') (hω : ω ∉ privacyLowStates E E' D) :
    (rawWeight η G ω).toReal ≤ Real.exp (-η * D) := by
  by_cases htop : G ω = ⊤
  · simp [htop, (Real.exp_pos _).le]
  · have hnle : ¬(G ω).toReal ≤ D := by
      intro hle
      apply hω
      apply mem_privacyLowStates_iff E E' D ω |>.2
      rcases hG with hGE | hGE'
      · exact Or.inl ⟨by simpa [hGE] using htop, by simpa [hGE] using hle⟩
      · exact Or.inr ⟨by simpa [hGE'] using htop, by simpa [hGE'] using hle⟩
    rw [rawWeight_toReal, if_neg htop]
    apply Real.exp_le_exp.mpr
    have hDlt : D < (G ω).toReal := lt_of_not_ge hnle
    nlinarith

theorem unnormalizedMass_complement_le (η D : ℝ)
    (E E' G : Ω → ENNReal) (hη : 0 ≤ η) (hG : G = E ∨ G = E') :
    unnormalizedMass η G (privacyHighStates E E' D) ≤
      (Fintype.card Ω : ℝ) * Real.exp (-η * D) := by
  classical
  let H := privacyHighStates E E' D
  have hpoint : ∀ ω ∈ H,
      (rawWeight η G ω).toReal ≤ Real.exp (-η * D) := by
    intro ω hω
    exact rawWeight_toReal_le_exp_neg_threshold_of_not_low η D E E' G ω hη hG
      (mem_privacyHighStates_iff E E' D ω |>.1 hω)
  calc
    unnormalizedMass η G H ≤ ∑ _ω ∈ H, Real.exp (-η * D) := by
      exact Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
    _ = (H.card : ℝ) * Real.exp (-η * D) := by simp
    _ ≤ (Fintype.card Ω : ℝ) * Real.exp (-η * D) := by
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ H)) (Real.exp_pos _).le

theorem exp_neg_mul_bound_le_realPartition (η B : ℝ) (E : Ω → ENNReal)
    (hη : 0 ≤ η) (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B) :
    Real.exp (-η * B) ≤ realPartition η E := by
  obtain ⟨ω, hωfinite, hωB⟩ := hB
  calc
    Real.exp (-η * B) ≤ Real.exp (-η * (E ω).toReal) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ ≤ realPartition η E :=
      exp_neg_mul_energy_le_realPartition η E ω hωfinite

/-- On the low-energy set, the unnormalised masses of the two energy
landscapes differ by at most the local exponential factor. -/
theorem unnormalizedMass_low_le (η a Δ D : ℝ) (E E' : Ω → ENNReal)
    (hη : 0 ≤ η)
    (hlocal : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ) :
    unnormalizedMass η E (privacyLowStates E E' D) ≤
      Real.exp (privacyTheta η a Δ) *
        unnormalizedMass η E' (privacyLowStates E E' D) := by
  classical
  let L := privacyLowStates E E' D
  have hpoint : ∀ ω ∈ L,
      (rawWeight η E ω).toReal ≤
        Real.exp (privacyTheta η a Δ) * (rawWeight η E' ω).toReal := by
    intro ω hω
    rcases hlocal ω hω with ⟨hE, hE', hdiff⟩
    simpa only [privacyTheta, mul_assoc] using
      rawWeight_toReal_le_exp_mul η (a * Δ) E E' ω hη hE hE' hdiff
  calc
    unnormalizedMass η E L ≤
        ∑ ω ∈ L, Real.exp (privacyTheta η a Δ) *
          (rawWeight η E' ω).toReal := by
      exact Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
    _ = Real.exp (privacyTheta η a Δ) * unnormalizedMass η E' L := by
      simp only [unnormalizedMass, Finset.mul_sum]

/-- The crude unnormalised complement bound, rewritten relative to a
partition function with a state of energy at most `B`. -/
theorem unnormalizedMass_complement_le_kappa_mul_partition
    (η B D : ℝ) (E E' G H : Ω → ENNReal)
    (hη : 0 ≤ η) (hG : G = E ∨ G = E')
    (hHB : ∃ ω, H ω ≠ ⊤ ∧ (H ω).toReal ≤ B) :
    unnormalizedMass η G (privacyHighStates E E' D) ≤
      privacyKappa Ω η D B * realPartition η H := by
  have hcrude := unnormalizedMass_complement_le η D E E' G hη hG
  have hpartition :=
    exp_neg_mul_bound_le_realPartition η B H hη hHB
  have hkappa_nonneg : 0 ≤ privacyKappa Ω η D B := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hexp : Real.exp (-η * D) =
      Real.exp (-η * (D - B)) * Real.exp (-η * B) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    unnormalizedMass η G (privacyHighStates E E' D) ≤
        (Fintype.card Ω : ℝ) * Real.exp (-η * D) := hcrude
    _ = privacyKappa Ω η D B * Real.exp (-η * B) := by
      simp only [privacyKappa]
      rw [hexp]
      ring
    _ ≤ privacyKappa Ω η D B * realPartition η H :=
      mul_le_mul_of_nonneg_left hpartition hkappa_nonneg

/-- Comparison of the two partition functions used in the likelihood-ratio
argument. -/
theorem realPartition_comparison (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 0 ≤ η) (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hlocal : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ) :
    realPartition η E' ≤
      (Real.exp (privacyTheta η a Δ) + privacyKappa Ω η D B) *
        realPartition η E := by
  let L := privacyLowStates E E' D
  let H := privacyHighStates E E' D
  have hlow := unnormalizedMass_low_le η a Δ D E' E hη (by
    intro ω hω
    have hω' : ω ∈ privacyLowStates E E' D := by
      rw [privacyLowStates_comm E E' D]
      exact hω
    rcases hlocal ω hω' with ⟨hE, hE', hdiff⟩
    exact ⟨hE', hE, by simpa only [abs_sub_comm] using hdiff⟩)
  rw [← privacyLowStates_comm E E' D] at hlow
  have hhigh := unnormalizedMass_complement_le_kappa_mul_partition
    η B D E E' E' E hη (Or.inr rfl) hEB
  have hlowpart : unnormalizedMass η E L ≤ realPartition η E := by
    rw [realPartition_eq_low_add_complement η D E E' E]
    exact le_add_of_nonneg_right (by
      exact Finset.sum_nonneg fun ω _ ↦ ENNReal.toReal_nonneg)
  calc
    realPartition η E' = unnormalizedMass η E' L + unnormalizedMass η E' H :=
      realPartition_eq_low_add_complement η D E E' E'
    _ ≤ Real.exp (privacyTheta η a Δ) * unnormalizedMass η E L +
        privacyKappa Ω η D B * realPartition η E :=
      add_le_add hlow hhigh
    _ ≤ Real.exp (privacyTheta η a Δ) * realPartition η E +
        privacyKappa Ω η D B * realPartition η E := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hlowpart (Real.exp_pos _).le) le_rfl
    _ = (Real.exp (privacyTheta η a Δ) + privacyKappa Ω η D B) *
        realPartition η E := by ring

/-- Both Gibbs laws put at most `κ` mass outside the common low-energy set. -/
theorem finsetProbability_high_le_kappa (η B D : ℝ)
    (E E' G : Ω → ENNReal) (hη : 0 ≤ η) (hG : G = E ∨ G = E')
    (hGfinite : ∃ ω, G ω ≠ ⊤)
    (hGB : ∃ ω, G ω ≠ ⊤ ∧ (G ω).toReal ≤ B) :
    finsetProbability η G hGfinite (privacyHighStates E E' D) ≤
      privacyKappa Ω η D B := by
  rw [finsetProbability_eq_unnormalizedMass_div]
  apply (div_le_iff₀ (realPartition_pos η G hGfinite)).2
  exact unnormalizedMass_complement_le_kappa_mul_partition
    η B D E E' G G hη hG hGB

/-- Pointwise likelihood-ratio bound on the common low-energy set. -/
theorem probability_le_on_privacyLowStates
    (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 0 ≤ η) (hEfinite : ∃ ω, E ω ≠ ⊤)
    (hE'finite : ∃ ω, E' ω ≠ ⊤)
    (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hlocal : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ)
    (ω : Ω) (hω : ω ∈ privacyLowStates E E' D) :
    probability η E hEfinite ω ≤
      (Real.exp (2 * privacyTheta η a Δ) +
        Real.exp (privacyTheta η a Δ) * privacyKappa Ω η D B) *
          probability η E' hE'finite ω := by
  let θ := privacyTheta η a Δ
  let κ := privacyKappa Ω η D B
  rcases hlocal ω hω with ⟨hE, hE', hdiff⟩
  have hweight : (rawWeight η E ω).toReal ≤
      Real.exp θ * (rawWeight η E' ω).toReal := by
    simpa only [θ, privacyTheta, mul_assoc] using
      rawWeight_toReal_le_exp_mul η (a * Δ) E E' ω hη hE hE' hdiff
  have hpartition :=
    realPartition_comparison η B D a Δ E E' hη hEB hlocal
  have hZpos := realPartition_pos η E hEfinite
  have hZ'pos := realPartition_pos η E' hE'finite
  have hratio : realPartition η E' / realPartition η E ≤
      Real.exp θ + κ := by
    apply (div_le_iff₀ hZpos).2
    simpa only [θ, κ] using hpartition
  have hfactor_nonneg :
      0 ≤ Real.exp θ *
        ((rawWeight η E' ω).toReal / realPartition η E') := by
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg ENNReal.toReal_nonneg hZ'pos.le)
  have hrewrite :
      Real.exp θ * (rawWeight η E' ω).toReal / realPartition η E =
        (Real.exp θ *
          ((rawWeight η E' ω).toReal / realPartition η E')) *
            (realPartition η E' / realPartition η E) := by
    field_simp [hZpos.ne', hZ'pos.ne']
  have hexp_two : Real.exp θ * Real.exp θ = Real.exp (2 * θ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [probability_apply, probability_apply]
  simp only [div_eq_mul_inv] at hrewrite ⊢
  calc
    (rawWeight η E ω).toReal * (realPartition η E)⁻¹ ≤
        (Real.exp θ * (rawWeight η E' ω).toReal) *
          (realPartition η E)⁻¹ := by
      exact mul_le_mul_of_nonneg_right hweight (inv_nonneg.mpr hZpos.le)
    _ = (Real.exp θ *
          ((rawWeight η E' ω).toReal * (realPartition η E')⁻¹)) *
            (realPartition η E' * (realPartition η E)⁻¹) := by
      simpa only [div_eq_mul_inv] using hrewrite
    _ ≤ (Real.exp θ *
          ((rawWeight η E' ω).toReal * (realPartition η E')⁻¹)) *
            (Real.exp θ + κ) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [div_eq_mul_inv] using hratio) hfactor_nonneg
    _ = (Real.exp (2 * θ) + Real.exp θ * κ) *
        ((rawWeight η E' ω).toReal * (realPartition η E')⁻¹) := by
      rw [← hexp_two]
      ring
    _ = (Real.exp (2 * privacyTheta η a Δ) +
          Real.exp (privacyTheta η a Δ) * privacyKappa Ω η D B) *
        ((rawWeight η E' ω).toReal * (realPartition η E')⁻¹) := by
      rfl

/-- The tighter low-sublevel event bound used before adding the high-energy
tail in the proof of `lem:gibbs-privacy-comparison`. -/
theorem gibbsPrivacyComparison_low_finset_one_sided
    [DecidableEq Ω] (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 0 ≤ η) (hEfinite : ∃ ω, E ω ≠ ⊤)
    (hE'finite : ∃ ω, E' ω ≠ ⊤)
    (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hlocal : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ)
    (S : Finset Ω) :
    finsetProbability η E hEfinite (S ∩ privacyLowStates E E' D) ≤
      Real.exp (2 * privacyTheta η a Δ) *
          finsetProbability η E' hE'finite
            (S ∩ privacyLowStates E E' D) +
        Real.exp (privacyTheta η a Δ) * privacyKappa Ω η D B := by
  classical
  let T := S ∩ privacyLowStates E E' D
  let θ := privacyTheta η a Δ
  let κ := privacyKappa Ω η D B
  have hpoint : ∀ ω ∈ T,
      probability η E hEfinite ω ≤
        (Real.exp (2 * θ) + Real.exp θ * κ) *
          probability η E' hE'finite ω := by
    intro ω hω
    have hωL : ω ∈ privacyLowStates E E' D :=
      (Finset.mem_inter.mp hω).2
    simpa only [θ, κ] using probability_le_on_privacyLowStates
      η B D a Δ E E' hη hEfinite hE'finite hEB hlocal ω hωL
  have hcoeff : finsetProbability η E hEfinite T ≤
      (Real.exp (2 * θ) + Real.exp θ * κ) *
        finsetProbability η E' hE'finite T := by
    unfold finsetProbability
    calc
      (∑ ω ∈ T, probability η E hEfinite ω) ≤
          ∑ ω ∈ T, (Real.exp (2 * θ) + Real.exp θ * κ) *
            probability η E' hE'finite ω :=
        Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
      _ = (Real.exp (2 * θ) + Real.exp θ * κ) *
          ∑ ω ∈ T, probability η E' hE'finite ω := by
        simp only [Finset.mul_sum]
  have hTone : finsetProbability η E' hE'finite T ≤ 1 :=
    finsetProbability_le_one η E' hE'finite T
  have hkappa0 : 0 ≤ κ :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  change finsetProbability η E hEfinite T ≤
    Real.exp (2 * θ) * finsetProbability η E' hE'finite T +
      Real.exp θ * κ
  calc
    finsetProbability η E hEfinite T ≤
        (Real.exp (2 * θ) + Real.exp θ * κ) *
          finsetProbability η E' hE'finite T := hcoeff
    _ = Real.exp (2 * θ) * finsetProbability η E' hE'finite T +
        (Real.exp θ * κ) * finsetProbability η E' hE'finite T := by ring
    _ ≤ Real.exp (2 * θ) * finsetProbability η E' hE'finite T +
        (Real.exp θ * κ) * 1 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTone
        (mul_nonneg (Real.exp_pos _).le hkappa0))
    _ = Real.exp (2 * θ) * finsetProbability η E' hE'finite T +
        Real.exp θ * κ := by ring

/-- One direction of `lem:gibbs-privacy-comparison` for a finite event. -/
theorem gibbsPrivacyComparison_finset_one_sided
    (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 0 ≤ η) (hEfinite : ∃ ω, E ω ≠ ⊤)
    (hE'finite : ∃ ω, E' ω ≠ ⊤)
    (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hlocal : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ)
    (S : Finset Ω) :
    finsetProbability η E hEfinite S ≤
      Real.exp (2 * privacyTheta η a Δ) *
          finsetProbability η E' hE'finite S +
        (1 + Real.exp (privacyTheta η a Δ)) *
          privacyKappa Ω η D B := by
  classical
  let L := privacyLowStates E E' D
  let T := S ∩ L
  let R := S \ L
  let θ := privacyTheta η a Δ
  let κ := privacyKappa Ω η D B
  have hTRdisjoint : Disjoint T R := by
    exact Finset.disjoint_left.mpr fun ω hωT hωR ↦
      (Finset.mem_sdiff.mp hωR).2 (Finset.mem_inter.mp hωT).2
  have hTRunion : T ∪ R = S := by
    ext ω
    simp only [T, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨hωS, _⟩ | ⟨hωS, _⟩) <;> exact hωS
    · intro hωS
      by_cases hωL : ω ∈ L
      · exact Or.inl ⟨hωS, hωL⟩
      · exact Or.inr ⟨hωS, hωL⟩
  have hsplit : finsetProbability η E hEfinite S =
      finsetProbability η E hEfinite T +
        finsetProbability η E hEfinite R := by
    unfold finsetProbability
    rw [← hTRunion, Finset.sum_union hTRdisjoint]
  have hpoint : ∀ ω ∈ T,
      probability η E hEfinite ω ≤
        (Real.exp (2 * θ) + Real.exp θ * κ) *
          probability η E' hE'finite ω := by
    intro ω hω
    have hωL : ω ∈ privacyLowStates E E' D := by
      exact (Finset.mem_inter.mp hω).2
    simpa only [θ, κ] using probability_le_on_privacyLowStates
      η B D a Δ E E' hη hEfinite hE'finite hEB hlocal ω hωL
  have hlowCoeff : finsetProbability η E hEfinite T ≤
      (Real.exp (2 * θ) + Real.exp θ * κ) *
        finsetProbability η E' hE'finite T := by
    unfold finsetProbability
    calc
      (∑ ω ∈ T, probability η E hEfinite ω) ≤
          ∑ ω ∈ T, (Real.exp (2 * θ) + Real.exp θ * κ) *
            probability η E' hE'finite ω := by
        exact Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
      _ = (Real.exp (2 * θ) + Real.exp θ * κ) *
          ∑ ω ∈ T, probability η E' hE'finite ω := by
        simp only [Finset.mul_sum]
  have hTsubsetS : T ⊆ S := by
    intro ω hω
    exact (Finset.mem_inter.mp hω).1
  have hTmono : finsetProbability η E' hE'finite T ≤
      finsetProbability η E' hE'finite S :=
    finsetProbability_mono η E' hE'finite hTsubsetS
  have hTone : finsetProbability η E' hE'finite T ≤ 1 :=
    finsetProbability_le_one η E' hE'finite T
  have hkappa_nonneg : 0 ≤ κ := by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hlow : finsetProbability η E hEfinite T ≤
      Real.exp (2 * θ) * finsetProbability η E' hE'finite S +
        Real.exp θ * κ := by
    calc
      finsetProbability η E hEfinite T ≤
          (Real.exp (2 * θ) + Real.exp θ * κ) *
            finsetProbability η E' hE'finite T := hlowCoeff
      _ = Real.exp (2 * θ) * finsetProbability η E' hE'finite T +
          (Real.exp θ * κ) * finsetProbability η E' hE'finite T := by ring
      _ ≤ Real.exp (2 * θ) * finsetProbability η E' hE'finite S +
          (Real.exp θ * κ) * 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hTmono (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left hTone
            (mul_nonneg (Real.exp_pos _).le hkappa_nonneg))
      _ = Real.exp (2 * θ) * finsetProbability η E' hE'finite S +
          Real.exp θ * κ := by ring
  have hRsubsetHigh : R ⊆ privacyHighStates E E' D := by
    intro ω hω
    apply mem_privacyHighStates_iff E E' D ω |>.2
    exact (Finset.mem_sdiff.mp hω).2
  have hhigh : finsetProbability η E hEfinite R ≤ κ := by
    calc
      finsetProbability η E hEfinite R ≤
          finsetProbability η E hEfinite (privacyHighStates E E' D) :=
        finsetProbability_mono η E hEfinite hRsubsetHigh
      _ ≤ privacyKappa Ω η D B :=
        finsetProbability_high_le_kappa η B D E E' E hη (Or.inl rfl)
          hEfinite hEB
      _ = κ := rfl
  calc
    finsetProbability η E hEfinite S =
        finsetProbability η E hEfinite T +
          finsetProbability η E hEfinite R := hsplit
    _ ≤ (Real.exp (2 * θ) * finsetProbability η E' hE'finite S +
          Real.exp θ * κ) + κ := add_le_add hlow hhigh
    _ = Real.exp (2 * privacyTheta η a Δ) *
          finsetProbability η E' hE'finite S +
        (1 + Real.exp (privacyTheta η a Δ)) *
          privacyKappa Ω η D B := by
      dsimp [θ, κ]
      ring

/-- A bounded-energy witness supplies the finiteness witness required by the
generic Gibbs construction. -/
def finiteStateOfEnergyBound (E : Ω → ENNReal) (B : ℝ)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B) :
    ∃ ω, E ω ≠ ⊤ :=
  ⟨hB.choose, hB.choose_spec.1⟩

/-- `lem:gibbs-privacy-comparison`, including both symmetric directions, for
a finite event.  The local hypothesis explicitly asserts finiteness so that
the real absolute difference is meaningful. -/
theorem gibbs_privacy_comparison_finset
    (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 0 ≤ η)
    (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hE'B : ∃ ω, E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ B)
    (hlocal : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ)
    (S : Finset Ω) :
    (finsetProbability η E (finiteStateOfEnergyBound E B hEB) S ≤
      Real.exp (2 * privacyTheta η a Δ) *
          finsetProbability η E' (finiteStateOfEnergyBound E' B hE'B) S +
        (1 + Real.exp (privacyTheta η a Δ)) *
          privacyKappa Ω η D B) ∧
    (finsetProbability η E' (finiteStateOfEnergyBound E' B hE'B) S ≤
      Real.exp (2 * privacyTheta η a Δ) *
          finsetProbability η E (finiteStateOfEnergyBound E B hEB) S +
        (1 + Real.exp (privacyTheta η a Δ)) *
          privacyKappa Ω η D B) := by
  have hlocal' : ∀ ω ∈ privacyLowStates E' E D,
      E' ω ≠ ⊤ ∧ E ω ≠ ⊤ ∧
        |(E' ω).toReal - (E ω).toReal| ≤ a * Δ := by
    intro ω hω
    have hω' : ω ∈ privacyLowStates E E' D := by
      rw [privacyLowStates_comm E E' D]
      exact hω
    rcases hlocal ω hω' with ⟨hE, hE', hdiff⟩
    exact ⟨hE', hE, by simpa only [abs_sub_comm] using hdiff⟩
  constructor
  · exact gibbsPrivacyComparison_finset_one_sided η B D a Δ E E'
      hη (finiteStateOfEnergyBound E B hEB)
      (finiteStateOfEnergyBound E' B hE'B) hEB hlocal S
  · exact gibbsPrivacyComparison_finset_one_sided η B D a Δ E' E
      hη (finiteStateOfEnergyBound E' B hE'B)
      (finiteStateOfEnergyBound E B hEB) hE'B hlocal' S

/-- `lem:gibbs-privacy-comparison` in its paper-facing form.  The low-energy
set is stated as the extended-real sublevel of `min E E'`, and the event is an
arbitrary `Set`.  Separate assumptions `0 ≤ a` and `0 ≤ Δ` are unnecessary:
the proof only uses the asserted bound by their product. -/
theorem gibbs_privacy_comparison
    (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 1 ≤ η) (hB0 : 0 ≤ B) (hDB : B < D)
    (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hE'B : ∃ ω, E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ B)
    (hlocal : ∀ ω, min (E ω) (E' ω) ≤ ENNReal.ofReal D →
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ)
    (S : Set Ω) :
    (setProbability η E (finiteStateOfEnergyBound E B hEB) S ≤
      Real.exp (2 * privacyTheta η a Δ) *
          setProbability η E' (finiteStateOfEnergyBound E' B hE'B) S +
        (1 + Real.exp (privacyTheta η a Δ)) *
          privacyKappa Ω η D B) ∧
    (setProbability η E' (finiteStateOfEnergyBound E' B hE'B) S ≤
      Real.exp (2 * privacyTheta η a Δ) *
          setProbability η E (finiteStateOfEnergyBound E B hEB) S +
        (1 + Real.exp (privacyTheta η a Δ)) *
          privacyKappa Ω η D B) := by
  have hD0 : 0 ≤ D := by linarith
  have hlocalLow : ∀ ω ∈ privacyLowStates E E' D,
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ := by
    intro ω hω
    exact hlocal ω ((mem_privacyLowStates_iff_min_le E E' D hD0 ω).1 hω)
  have hη0 : 0 ≤ η := by linarith
  have hfinset := gibbs_privacy_comparison_finset η B D a Δ E E'
    hη0 hEB hE'B hlocalLow (eventFinset S)
  simpa only [← setProbability_eq_finsetProbability] using hfinset

end

end MetricVoting.Gibbs


