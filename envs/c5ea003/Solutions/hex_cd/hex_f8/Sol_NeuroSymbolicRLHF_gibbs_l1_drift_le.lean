-- Prove2me | solution 1 for NeuroSymbolicRLHF.gibbs_l1_drift_le
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T07:22:46.659109+00:00
-- url     : https://prove2.me/submissions/14b09954-9333-40b4-8459-a414401690ad

-- Sol generated from Speculative/AutoResearch/NeuroSymbolicRLHFRobustness.lean
import Mathlib
import Definitions.hex_8a.hex_1a.Def_Speculative_AutoResearch_NeuroSymbolicRLHFObjective
import Definitions.hex_14.hex_18.Def_Speculative_AutoResearch_NeuroSymbolicRLHFRobustness
import Theorems.hex_bb.hex_d2.Thm_NeuroSymbolicRLHF_gibbs_ge_ref_mul
import Theorems.hex_a2.hex_87.Thm_NeuroSymbolicRLHF_gibbs_le_ref_mul
/-
Copyright (c) 2025. All rights reserved.

# Robustness, Preference Identifiability and Convex Duality for the RLHF Objective

Second research cycle, building directly on
`Catalog.Shared.NeuroSymbolicRLHFObjective` (variational principle, three-point
identity, torsor structure of exponential tilting).

Contents:

* **Preference identifiability (logistic ⋈ order theory).**  Bradley–Terry
  preference probabilities determine the reward *exactly up to an additive
  constant*, hence they determine the RLHF optimum uniquely: RLHF on preference
  data is a well-posed problem.
* **DPO reparametrisation.**  The map `reward ↦ optimal policy` is a bijection
  between rewards modulo constants and full-support policies; the inverse is the
  implicit reward `β log(π/π_SFT)`.
* **Convex duality.**  The free energy is convex, monotone and `1`-Lipschitz for
  the sup-norm in the reward, all obtained from the variational principle
  (a supremum of affine functionals).
* **Reward-model misspecification ("reward hacking") bound.**  If the learned
  reward is uniformly `ε`-close to the true reward, the policy it produces loses
  at most `2ε` of true regularised value.  The factor `2` is structural.
* **No policy collapse.**  Pointwise two-sided bounds
  `π_SFT(i) e^{-(M-m)/β} ≤ π*(i) ≤ π_SFT(i) e^{(M-m)/β)}`, an `L¹` drift bound
  `‖π* - π_SFT‖₁ ≤ e^{(M-m)/β} - 1`, and the limit `π* → π_SFT` as `β → ∞`.

Every theorem is proved; no `sorry`, no `native_decide`.
-/

open Finset Real BigOperators Filter Topology

noncomputable section

open NeuroSymbolicRLHF

variable {ι : Type*} [Fintype ι]

/-! ## Preference identifiability: Bradley–Terry data pins the reward down to a
constant -/






/-! ## DPO reparametrisation -/




/-! ## Convex duality for the free energy -/






/-! ## No policy collapse: two-sided support bounds and `L¹` drift -/








open NeuroSymbolicRLHF in
theorem solution{β m M : ℝ} (hβ : 0 < β) {ref r : ι → ℝ} [Nonempty ι]
    (href : IsPosProb ref) (hm : ∀ i, m ≤ r i) (hM : ∀ i, r i ≤ M) :
    ∑ i, |gibbs β ref r i - ref i| ≤ Real.exp ((M - m) / β) - 1 := by
  have hmM : m ≤ M := le_trans (hm (Classical.arbitrary ι)) (hM (Classical.arbitrary ι))
  have hd : 0 ≤ (M - m) / β := div_nonneg (by linarith) hβ.le
  have hE1 : 1 ≤ Real.exp ((M - m) / β) := Real.one_le_exp hd
  have hterm : ∀ i : ι, |gibbs β ref r i - ref i| ≤ ref i * (Real.exp ((M - m) / β) - 1) := by
    intro i
    have hup := gibbs_le_ref_mul hβ href hm hM i
    have hlo := gibbs_ge_ref_mul hβ href hm hM i
    have hge : 1 - Real.exp (-((M - m) / β)) ≤ Real.exp ((M - m) / β) - 1 := by
      have h0 : 0 < Real.exp ((M - m) / β) := Real.exp_pos _
      have hprod : Real.exp (-((M - m) / β)) * Real.exp ((M - m) / β) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [hE1, h0, hprod, sq_nonneg (Real.exp ((M - m) / β) - 1)]
    rw [abs_le]
    constructor
    · have : ref i * (1 - Real.exp (-((M - m) / β))) ≤ ref i * (Real.exp ((M - m) / β) - 1) :=
        mul_le_mul_of_nonneg_left hge (href.pos i).le
      nlinarith [hlo, this]
    · nlinarith [hup]
  calc ∑ i, |gibbs β ref r i - ref i|
      ≤ ∑ i, ref i * (Real.exp ((M - m) / β) - 1) := Finset.sum_le_sum fun i _ => hterm i
    _ = Real.exp ((M - m) / β) - 1 := by rw [← Finset.sum_mul, href.sum_one, one_mul]
