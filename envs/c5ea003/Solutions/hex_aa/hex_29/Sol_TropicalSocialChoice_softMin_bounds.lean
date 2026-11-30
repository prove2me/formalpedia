-- Prove2me | solution 1 for TropicalSocialChoice.softMin_bounds
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T14:02:24.754568+00:00
-- url     : https://prove2.me/submissions/e51172f5-3f75-4f48-8a64-31756b638525

-- Sol generated from Probability/TropicalSocialChoice.lean
import Mathlib
import Definitions.hex_6d.hex_e1.Def_Probability_TropicalSocialChoice
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Tropical social choice: a min-plus Arrow theorem

We work in the tropical (min-plus) semiring `TR = Tropical (WithTop ℝ)` of *extended
costs*: tropical addition is `min` (the better of two costs), tropical multiplication is
ordinary addition of costs, the tropical `0` is `⊤` ("infinitely bad") and the tropical
`1` is the real number `0` ("neutral").

A *tropical social welfare function* on `n` voters is a map `f : TRⁿ → TR` subject to

* `IsTropLinear f` : `f x = ⨁ᵢ aᵢ ⊙ xᵢ` for some coefficient vector `a` (tropical
  linearity — this is the tropical analogue of *independence of irrelevant
  alternatives*: the aggregate is assembled coordinatewise, with no cross terms);
* `TropPareto f` : `f (c, …, c) = c` (unanimity / tropical Pareto);
* `TropScaleInv f` : `f (x ⊙ y) = f x ⊙ f y` (tropical multiplicativity: aggregating a
  sum of two cost profiles is the same as summing the two aggregates — the tropical
  analogue of *neutrality under a common change of scale*).

## Main results

* `tropical_arrow` : the three axioms force `f` to be the projection `x ↦ x k` for a
  unique voter `k` — a *tropical dictator*.
* `isTropLinear_of_tropIIA`, `tropical_arrow_of_tropIIA`, `tropical_arrow_tropIIA_iff` :
  linearity is in fact *derivable*, so the theorem holds with the weaker hypothesis
  `TropIIA` (preservation of tropical addition) in place of `IsTropLinear`.
* `tropForm_sandwich` : every unanimous tropical linear rule lies between the Rawlsian
  rule and the minimum rule of its oligarchy `{i | aᵢ = 1}`.
* `tropical_arrow_iff`, `tropicalSWF_eq_range_tropDictator` : the exact characterisation
  and the corresponding set equality; distinct voters give distinct dictators
  (`tropDictator_injective`).
* `exists_nondictatorial_of_tropPareto_tropIIA` : dropping only tropical
  multiplicativity, the "Rawlsian" rule `x ↦ ⨁ᵢ xᵢ` (the minimum cost, i.e. maximin) is
  tropically linear, satisfies tropical IIA and tropical Pareto, and is *not*
  dictatorial.  This confirms the conjecture that the weaker tropical axiom system
  admits non-dictatorial rules.
* `softMin_tendsto_inf'`, `trop_inf'_eq_tropCoalition` : the classical (zero
  temperature, Maslov dequantisation) limit.  The Boltzmann aggregator
  `-(1/t) log ∑ᵢ exp (-t yᵢ)` converges as `t → ∞` to the tropical coalition rule, and
  the tropical rule is literally the tropicalisation of that limit.
* `arrow_classical_dictatorship` : the *ordinal* rule induced by a tropical social
  welfare function ranks alternatives exactly as voter `k` does — Arrow's conclusion.
  The induced rule of a dictator satisfies classical Pareto and classical IIA
  (`dictator_classical_IIA`), while the non-dictatorial Rawlsian rule violates
  classical IIA (`rawlsian_violates_classical_IIA`), which is precisely why it escapes
  Arrow's theorem.
-/

open TropicalSocialChoice

open Finset Filter Tropical





/-! ## The axioms -/


variable {n : ℕ}








/-! ### Basic properties of tropical linear forms -/











/-! ### Tropical linearity is *derivable* from the other two axioms -/





/-! ### The dictator satisfies every axiom -/







/-! ## The tropical Arrow theorem -/








/-! ## Escaping the theorem: coalition (Rawlsian) rules -/


variable {n : ℕ}
















/-! ## The classical limit: Maslov dequantisation -/


variable {ι : Type*}







/-! ## Reduction to classical (ordinal) social choice -/


variable {n : ℕ} {α : Type*}










open TropicalSocialChoice in
theorem solution(s : Finset ι) (hs : s.Nonempty) (y : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    s.inf' hs y - Real.log s.card / t ≤ softMin s t y ∧ softMin s t y ≤ s.inf' hs y := by
  set m := s.inf' hs y with hm
  obtain ⟨i₀, hi₀s, hi₀⟩ := Finset.exists_mem_eq_inf' hs y
  have hpos : 0 < ∑ i ∈ s, Real.exp (-(t * y i)) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hlb : Real.exp (-(t * m)) ≤ ∑ i ∈ s, Real.exp (-(t * y i)) := by
    refine (Finset.single_le_sum (f := fun i => Real.exp (-(t * y i)))
      (fun i _ => (Real.exp_pos _).le) hi₀s).trans_eq' ?_
    rw [hm, hi₀]
  have hub : ∑ i ∈ s, Real.exp (-(t * y i)) ≤ s.card * Real.exp (-(t * m)) := by
    calc ∑ i ∈ s, Real.exp (-(t * y i)) ≤ ∑ _i ∈ s, Real.exp (-(t * m)) :=
          Finset.sum_le_sum fun i hi =>
            Real.exp_le_exp.mpr (by nlinarith [Finset.inf'_le (f := y) hi])
      _ = s.card * Real.exp (-(t * m)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hlog1 : -(t * m) ≤ Real.log (∑ i ∈ s, Real.exp (-(t * y i))) := by
    simpa using Real.log_le_log (Real.exp_pos _) hlb
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hlog2 : Real.log (∑ i ∈ s, Real.exp (-(t * y i))) ≤ Real.log s.card + -(t * m) := by
    have := Real.log_le_log hpos hub
    rwa [Real.log_mul (ne_of_gt hcard) (Real.exp_ne_zero _), Real.log_exp] at this
  have hinv : (0 : ℝ) ≤ 1 / t := by positivity
  constructor
  · have h2 := mul_le_mul_of_nonneg_left hlog2 hinv
    have e2 : (1 / t) * (Real.log s.card + -(t * m)) = Real.log s.card / t - m := by
      field_simp; ring
    rw [e2] at h2
    simp only [softMin]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hlog1 hinv
    have e1 : (1 / t) * (-(t * m)) = -m := by field_simp
    rw [e1] at h1
    simp only [softMin]
    linarith
