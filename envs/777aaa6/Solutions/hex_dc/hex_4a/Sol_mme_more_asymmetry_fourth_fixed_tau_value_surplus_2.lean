-- Prove2me | solution 2 for mme_more_asymmetry_fourth_fixed_tau_value_surplus
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-09-22T22:00:03.551536+00:00
-- url     : https://prove2.me/submissions/2178c494-e09b-4143-87d4-4115ef54e4d9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_a0.Def_mme_stothers_fourth_data
import Definitions.hex_4a.hex_2d.Def_mme_six_symmetrized_tau_value
import Theorems.hex_e5.hex_ac.Thm_mme_more_asymmetry_fixed_tau_cofinal_six_extraction_real_tau
import Theorems.hex_e0.hex_f2.Thm_mme_HasTauValueAtLeast_of_cofinal_finite_extractions

open MME BigOperators Filter

universe u

set_option autoImplicit false

theorem solution
    {K : Type u} [Field K] :
    ∃ V : ℝ, (2401 : ℝ) < V ∧
      HasSixSymmetricTauValueAtLeast
        (MME.StothersFourth.cwFourthObj K 5)
        (3952233 / 5000000) V := by
  obtain ⟨V, hV, hdata⟩ :=
    mme_more_asymmetry_fixed_tau_cofinal_six_extraction_real_tau (K := K)
  obtain ⟨s, error, hs, herror, hextract⟩ := hdata
  have hV0 : 0 ≤ V := by
    nlinarith
  have hV6 : 0 ≤ V ^ (6 : ℕ) := pow_nonneg hV0 _
  refine ⟨V, hV, ?_⟩
  unfold HasSixSymmetricTauValueAtLeast
  exact mme_HasTauValueAtLeast_of_cofinal_finite_extractions
    (sixSymmetrization (MME.StothersFourth.cwFourthObj K 5))
    (3952233 / 5000000) (V ^ (6 : ℕ)) hV6 s hs error herror hextract
