-- Prove2me | solution 1 for KServer.card_add_two_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-31T07:36:38.89783+00:00
-- url     : https://prove2.me/submissions/c59045b2-659c-4673-be43-c975a1a9c990

import Mathlib
import Definitions.hex_6d.hex_48.Def_KServer_workfunctionU
import Theorems.hex_3d.hex_41.Thm_KServer_extended_cost_lemma_injective
import Theorems.hex_c6.hex_97.Thm_KServer_workFnU_growth_card_add_two_inj

open KServer

/-- Spaces of exactly `k+2` points, the 2-evader problem: the Work Function Algorithm is
`k`-competitive.  This is the Extended Cost Lemma applied with `lam = k+1`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    [Fintype M] (hM : Fintype.card M = k + 2) (C₀ : Config k M) :
    ∃ A : OnlineAlgorithm k M, A.conf [] = C₀ ∧ IsCompetitive A (k : ℝ) := by
  have hcard : Fintype.card (Fin k) ≤ Fintype.card M := by
    rw [Fintype.card_fin, hM]; omega
  obtain ⟨X₀⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
  obtain ⟨c, hgrowth⟩ := workFnU_growth_card_add_two_inj k hk M hM C₀
  obtain ⟨A, hA0, hA⟩ :=
    extended_cost_lemma_injective k hk M C₀ (X₀ : Fin k → M) X₀.injective ((k : ℝ) + 1) c hgrowth
  refine ⟨A, hA0, ?_⟩
  have e : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
  rwa [e] at hA
