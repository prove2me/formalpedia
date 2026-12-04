-- Prove2me | Definitions.hex_04.hex_a8.Def_MetricVoting_Gibbs_Moments
-- name    : MetricVoting_Gibbs_Moments
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:44:12.709183+00:00
-- url     : https://prove2.me/theorems/04a814f3-32ba-59f8-b0f8-89972d78c951
-- title:
--   Finite Gibbs moment and weighted-tail bounds
-- statement:
--   This file formalizes `lem:gibbs-moments`.  Infinite-energy states are omitted
--   from the tail sum and have zero Gibbs probability.  The weighted-tail theorem
--   takes the monotonicity condition from the manuscript as an explicit
--   `AntitoneOn` hypothesis; the moment theorem verifies that condition at the
--   manuscript's cutoff `B + r + 2`.

import Definitions.hex_4a.hex_72.Def_MetricVoting_Gibbs_Variational
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite Gibbs moment and weighted-tail bounds

This file formalizes `lem:gibbs-moments`.  Infinite-energy states are omitted
from the tail sum and have zero Gibbs probability.  The weighted-tail theorem
takes the monotonicity condition from the manuscript as an explicit
`AntitoneOn` hypothesis; the moment theorem verifies that condition at the
manuscript's cutoff `B + r + 2`.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal
open Set

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The polynomially weighted exponential kernel occurring in the Gibbs tail
estimate. -/
def weightedKernel (η : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ r * Real.exp (-η * t)

/-- The finite-energy states above a real threshold. -/
def tailStates (E : Ω → ENNReal) (M : ℝ) : Finset Ω :=
  Finset.univ.filter fun ω ↦ E ω ≠ ⊤ ∧ M < (E ω).toReal

/-- The weighted Gibbs mass above a threshold. -/
def weightedTail (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (r : ℕ) (M : ℝ) : ℝ :=
  ∑ ω ∈ tailStates E M,
    probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r

/-- The `r`-th shifted energy moment under a finite Gibbs law. -/
def shiftedEnergyMoment (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (r : ℕ) : ℝ :=
  ∑ ω : Ω, probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r

theorem weightedKernel_nonneg (η : ℝ) (r : ℕ) {t : ℝ} (ht : -1 ≤ t) :
    0 ≤ weightedKernel η r t := by
  exact mul_nonneg (pow_nonneg (by linarith) r) (Real.exp_pos _).le

/-- A derivative check used to instantiate the monotonicity hypothesis in the
moment estimate. -/
theorem weightedKernel_antitoneOn (η : ℝ) (r : ℕ) (M : ℝ)
    (hη : 1 ≤ η) (hM : 0 ≤ M) (hrM : (r : ℝ) ≤ 1 + M) :
    AntitoneOn (weightedKernel η r) (Ici M) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici M)
  · change ContinuousOn
      (fun t : ℝ ↦ (1 + t) ^ r * Real.exp (-η * t)) (Ici M)
    fun_prop
  · change DifferentiableOn ℝ
      (fun t : ℝ ↦ (1 + t) ^ r * Real.exp (-η * t)) (interior (Ici M))
    fun_prop
  · intro x hx
    have hMx : M < x := by
      simpa only [interior_Ici, mem_Ioi] using hx
    have hxbase : 0 ≤ 1 + x := by linarith
    have hrx : (r : ℝ) ≤ 1 + x := by linarith
    have hscale : 1 + x ≤ η * (1 + x) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hη hxbase
    have hrscale : (r : ℝ) - η * (1 + x) ≤ 0 := by linarith
    have hderiv : HasDerivAt (weightedKernel η r)
        ((r : ℝ) * (1 + x) ^ (r - 1) * Real.exp (-η * x) +
          (1 + x) ^ r * (-η) * Real.exp (-η * x)) x := by
      have hpow := ((hasDerivAt_id x).const_add 1).pow r
      have hexp := ((hasDerivAt_id x).const_mul (-η)).exp
      have hpow' : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ r)
          ((r : ℝ) * (1 + x) ^ (r - 1)) x := by
        convert hpow using 1
        all_goals simp
      have hexp' : HasDerivAt (fun y : ℝ ↦ Real.exp (-η * y))
          (-η * Real.exp (-η * x)) x := by
        convert hexp using 1
        all_goals simp
        all_goals ring
      unfold weightedKernel
      convert hpow'.mul hexp' using 1
      all_goals ring
    rw [hderiv.deriv]
    cases r with
    | zero =>
        simp only [Nat.cast_zero, zero_mul, Nat.zero_sub, pow_zero, one_mul,
          zero_add]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith))
          (Real.exp_pos _).le
    | succ k =>
        have hfactor :
            (((k + 1 : ℕ) : ℝ) * (1 + x) ^ k * Real.exp (-η * x) +
                (1 + x) ^ (k + 1) * (-η) * Real.exp (-η * x)) =
              ((1 + x) ^ k * Real.exp (-η * x)) *
                (((k + 1 : ℕ) : ℝ) - η * (1 + x)) := by
          rw [pow_succ]
          ring
        rw [Nat.succ_sub_one, hfactor]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg hxbase k) (Real.exp_pos _).le) hrscale

/-- `lem:gibbs-moments`, weighted-tail part.  The conclusion is exactly the
finite-state estimate in the manuscript, with monotonicity on `[M,∞)` stated
as an explicit hypothesis. -/
theorem gibbs_weighted_tail_bound (η B M : ℝ) (r : ℕ) (E : Ω → ENNReal)
    (hη : 1 ≤ η) (hM0 : 0 ≤ M)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hanti : AntitoneOn (weightedKernel η r) (Ici M)) :
    weightedTail η E hfinite r M ≤
      (Fintype.card Ω : ℝ) * (1 + M) ^ r * Real.exp (-η * (M - B)) := by
  obtain ⟨ω₀, hω₀finite, hω₀B⟩ := hB
  have hpartition : Real.exp (-η * B) ≤ realPartition η E := by
    have hweight : Real.exp (-η * B) ≤
        Real.exp (-η * (E ω₀).toReal) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hweight.trans
      (exp_neg_mul_energy_le_realPartition η E ω₀ hω₀finite)
  let R : ℝ := (1 + M) ^ r * Real.exp (-η * (M - B))
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (pow_nonneg (by linarith) r) (Real.exp_pos _).le
  have hterm : ∀ ω ∈ tailStates E M,
      probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r ≤ R := by
    intro ω hω
    have hωspec : E ω ≠ ⊤ ∧ M < (E ω).toReal := by
      simpa only [tailStates, Finset.mem_filter, Finset.mem_univ, true_and] using hω
    rcases hωspec with ⟨hωfinite, hMω⟩
    have hkernel : weightedKernel η r (E ω).toReal ≤ weightedKernel η r M :=
      hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_lt hMω)) (le_of_lt hMω)
    have hkernelM : 0 ≤ weightedKernel η r M :=
      weightedKernel_nonneg η r (by linarith)
    calc
      probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r =
          weightedKernel η r (E ω).toReal / realPartition η E := by
            rw [probability_apply_of_finite η E hfinite ω hωfinite]
            simp only [finiteEnergy, weightedKernel]
            field_simp
      _ ≤ weightedKernel η r M / realPartition η E :=
        div_le_div_of_nonneg_right hkernel
          (realPartition_pos η E hfinite).le
      _ ≤ weightedKernel η r M / Real.exp (-η * B) :=
        div_le_div_of_nonneg_left hkernelM (Real.exp_pos _) hpartition
      _ = R := by
        dsimp [weightedKernel, R]
        have hexpid :
            Real.exp (-η * M) * (Real.exp (-η * B))⁻¹ =
              Real.exp (-η * (M - B)) := by
          rw [← Real.exp_neg, ← Real.exp_add]
          congr 1
          ring
        rw [div_eq_mul_inv]
        calc
          (1 + M) ^ r * Real.exp (-η * M) * (Real.exp (-η * B))⁻¹ =
              (1 + M) ^ r *
                (Real.exp (-η * M) * (Real.exp (-η * B))⁻¹) := by ring
          _ = (1 + M) ^ r * Real.exp (-η * (M - B)) := by rw [hexpid]
  calc
    weightedTail η E hfinite r M =
        ∑ ω ∈ tailStates E M,
          probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r := rfl
    _ ≤ ∑ _ω ∈ tailStates E M, R :=
      Finset.sum_le_sum fun ω hω ↦ hterm ω hω
    _ ≤ ∑ _ω : Ω, R := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro _ _ _
        exact hR
    _ = (Fintype.card Ω : ℝ) * (1 + M) ^ r * Real.exp (-η * (M - B)) := by
      simp [R, mul_assoc]

/-- The cutoff used by the manuscript to turn the tail estimate into a
uniform moment bound. -/
def momentCutoff (r : ℕ) (B : ℝ) : ℝ := B + r + 2

/-- One explicit admissible `C_{r,B}`.  It is deliberately elementary and is
twice the low-energy contribution at the manuscript's cutoff. -/
def momentConstant (r : ℕ) (B : ℝ) : ℝ :=
  2 * (1 + momentCutoff r B) ^ r

/-- The elementary two-step exponential comparison displayed in the moment
proof, at the cutoff `M_{r,B} = B + r + 2`. -/
theorem momentCutoff_exponential_comparison
    [Nonempty Ω] (η B : ℝ) (r : ℕ)
    (hη : 1 ≤ η) (hB0 : 0 ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η) :
    let M := momentCutoff r B
    (Fintype.card Ω : ℝ) * (1 + M) ^ r * Real.exp (-η * (M - B)) ≤
        (1 + M) ^ r * Real.exp (-η * ((r : ℝ) + 1)) ∧
      (1 + M) ^ r * Real.exp (-η * ((r : ℝ) + 1)) ≤
        (1 + M) ^ r * Real.exp (-((r : ℝ) + 1)) := by
  dsimp only
  let M := momentCutoff r B
  have hcardpos : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardexp : (Fintype.card Ω : ℝ) ≤ Real.exp η :=
    (Real.log_le_iff_le_exp hcardpos).mp hcard
  have hbase : 0 ≤ 1 + M := by
    dsimp [M, momentCutoff]
    positivity
  have hfirst :
      (Fintype.card Ω : ℝ) * (1 + M) ^ r * Real.exp (-η * (M - B)) ≤
        (1 + M) ^ r * Real.exp (-η * ((r : ℝ) + 1)) := by
    calc
      (Fintype.card Ω : ℝ) * (1 + M) ^ r * Real.exp (-η * (M - B)) =
          (1 + M) ^ r *
            ((Fintype.card Ω : ℝ) * Real.exp (-η * (M - B))) := by ring
      _ ≤ (1 + M) ^ r *
            (Real.exp η * Real.exp (-η * (M - B))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcardexp (Real.exp_pos _).le)
          (pow_nonneg hbase r)
      _ = (1 + M) ^ r * Real.exp (-η * ((r : ℝ) + 1)) := by
        rw [← Real.exp_add]
        congr 2
        dsimp [M, momentCutoff]
        ring
  have hexponent : -η * ((r : ℝ) + 1) ≤ -((r : ℝ) + 1) := by
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  refine ⟨hfirst, ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent)
    (pow_nonneg hbase r)

/-- `lem:gibbs-moments`, moment part, with the explicit constant
`2 (1 + B + r + 2)^r`. -/
theorem gibbs_shifted_energy_moment_bound (η B : ℝ) (r : ℕ) (E : Ω → ENNReal)
    (hη : 1 ≤ η) (hB0 : 0 ≤ B)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η) :
    shiftedEnergyMoment η E hfinite r ≤ momentConstant r B := by
  classical
  let M := momentCutoff r B
  have hM0 : 0 ≤ M := by
    dsimp [M, momentCutoff]
    positivity
  have hrM : (r : ℝ) ≤ 1 + M := by
    dsimp [M, momentCutoff]
    linarith
  have hanti : AntitoneOn (weightedKernel η r) (Ici M) :=
    weightedKernel_antitoneOn η r M hη hM0 hrM
  have htail := gibbs_weighted_tail_bound η B M r E hη hM0 hfinite hB hanti
  have hcardpos : 0 < (Fintype.card Ω : ℝ) := by
    obtain ⟨ω, _⟩ := hfinite
    letI : Nonempty Ω := ⟨ω⟩
    exact_mod_cast Fintype.card_pos
  have hcardexp : (Fintype.card Ω : ℝ) ≤ Real.exp η := by
    exact (Real.log_le_iff_le_exp hcardpos).mp hcard
  have hgap : 1 ≤ M - B := by
    dsimp [M, momentCutoff]
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hexponent : -η * (M - B) ≤ -η := by
    nlinarith
  have hexp : Real.exp (-η * (M - B)) ≤ Real.exp (-η) :=
    Real.exp_le_exp.mpr hexponent
  have hfactor :
      (Fintype.card Ω : ℝ) * Real.exp (-η * (M - B)) ≤ 1 := by
    calc
      (Fintype.card Ω : ℝ) * Real.exp (-η * (M - B)) ≤
          Real.exp η * Real.exp (-η * (M - B)) :=
        mul_le_mul_of_nonneg_right hcardexp (Real.exp_pos _).le
      _ ≤ Real.exp η * Real.exp (-η) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have htailSimple : weightedTail η E hfinite r M ≤ (1 + M) ^ r := by
    calc
      weightedTail η E hfinite r M ≤
          (Fintype.card Ω : ℝ) * (1 + M) ^ r *
            Real.exp (-η * (M - B)) := htail
      _ = (1 + M) ^ r *
          ((Fintype.card Ω : ℝ) * Real.exp (-η * (M - B))) := by ring
      _ ≤ (1 + M) ^ r * 1 := by
        exact mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by linarith) r)
      _ = (1 + M) ^ r := by ring
  let lowStates : Finset Ω :=
    Finset.univ.filter fun ω ↦ E ω = ⊤ ∨ (E ω).toReal ≤ M
  have hsplit : Finset.univ = lowStates ∪ tailStates E M := by
    ext ω
    simp only [lowStates, tailStates, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and]
    by_cases htop : E ω = ⊤
    · simp [htop]
    · by_cases hle : (E ω).toReal ≤ M
      · simp [htop, hle]
      · have hlt : M < (E ω).toReal := lt_of_not_ge hle
        simp [htop, hle, hlt]
  have hdisjoint : Disjoint lowStates (tailStates E M) := by
    refine Finset.disjoint_left.mpr ?_
    intro ω hlow htail
    have hlow' : E ω = ⊤ ∨ (E ω).toReal ≤ M := by
      simpa only [lowStates, Finset.mem_filter, Finset.mem_univ, true_and] using hlow
    have htail' : E ω ≠ ⊤ ∧ M < (E ω).toReal := by
      simpa only [tailStates, Finset.mem_filter, Finset.mem_univ, true_and] using htail
    rcases hlow' with htop | hle
    · exact htail'.1 htop
    · exact (not_lt_of_ge hle) htail'.2
  have hlow :
      (∑ ω ∈ lowStates,
          probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r) ≤
        (1 + M) ^ r := by
    have hpoint : ∀ ω ∈ lowStates,
        probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r ≤
          probability η E hfinite ω * (1 + M) ^ r := by
      intro ω hω
      have hωspec : E ω = ⊤ ∨ (E ω).toReal ≤ M := by
        simpa only [lowStates, Finset.mem_filter, Finset.mem_univ, true_and] using hω
      rcases hωspec with htop | hle
      · rw [probability_apply_of_infinite η E hfinite ω htop]
        simp
      · apply mul_le_mul_of_nonneg_left _ (probability_nonneg η E hfinite ω)
        exact pow_le_pow_left₀
          (add_nonneg zero_le_one ENNReal.toReal_nonneg) (by
          linarith) r
    calc
      (∑ ω ∈ lowStates,
          probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r) ≤
          ∑ ω ∈ lowStates,
            probability η E hfinite ω * (1 + M) ^ r :=
        Finset.sum_le_sum fun ω hω ↦ hpoint ω hω
      _ = (∑ ω ∈ lowStates, probability η E hfinite ω) * (1 + M) ^ r := by
        rw [Finset.sum_mul]
      _ ≤ 1 * (1 + M) ^ r := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) r)
        calc
          (∑ ω ∈ lowStates, probability η E hfinite ω) ≤
              ∑ ω : Ω, probability η E hfinite ω := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.filter_subset _ _
            · intro ω _ _
              exact probability_nonneg η E hfinite ω
          _ = 1 := sum_probability_eq_one η E hfinite
      _ = (1 + M) ^ r := one_mul _
  calc
    shiftedEnergyMoment η E hfinite r =
        (∑ ω ∈ lowStates,
            probability η E hfinite ω * (1 + finiteEnergy E ω) ^ r) +
          weightedTail η E hfinite r M := by
      rw [shiftedEnergyMoment, weightedTail, ← Finset.sum_union hdisjoint, ← hsplit]
    _ ≤ (1 + M) ^ r + (1 + M) ^ r := add_le_add hlow htailSimple
    _ = momentConstant r B := by
      simp [momentConstant, M]
      ring

end

end MetricVoting.Gibbs


