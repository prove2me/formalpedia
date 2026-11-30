-- Prove2me | solution 1 for mme_CW_q6_coupled_hash_survivors_below_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-24T05:48:20.875621+00:00
-- url     : https://prove2.me/submissions/0f78fc92-dd33-4cad-91e4-6eb007819d6c

import Theorems.hex_9f.hex_62.Thm_mme_CW_q6_coupled_hash_pruned_block_certificate_below_raw
import Theorems.hex_1b.hex_e4.Thm_mme_independent_blocks_form_direct_sum_restrict_enum_genDim
import Theorems.hex_26.hex_70.Thm_mme_bigAdd_mono_restrict

open MME BigOperators Filter

universe u

theorem solution
    {K : Type u} [Field K]
    (tau : ℝ) (htau : 2 ≤ 3 * tau)
    (V : ℝ) (hV : 0 ≤ V)
    (hVlt :
      V < 4 * (6 : ℝ) ^ (3 * tau) *
        ((6 : ℝ) ^ (3 * tau) + 2)) :
    ∀ᶠ N : ℕ in atTop,
      let lambda : ℝ := 2 / ((6 : ℝ) ^ (3 * tau) + 2)
      let L : ℕ := ⌊lambda * (N : ℝ)⌋₊
      let G : ℕ := N - L
      let side : ℕ := 36 ^ (2 * G) * 6 ^ (2 * L)
      (0 < L ∧ L + G = N ∧ 341 * L < 100 * G) →
      ∃ k : ℕ,
        TensorObj.Restrict
          (TensorObj.bigAdd (fun _ : Fin k => coupledQ6Survivor K L G))
          ((cyclicSymmetrization (coupledObj K 6)).kronPow (2 * N)) ∧
        V ^ (2 * N) ≤
          (k : ℝ) * (((side * side * side : ℕ) : ℝ) ^ tau) := by
  have hcert := mme_CW_q6_coupled_hash_pruned_block_certificate_below_raw
    (K := K) tau htau V hV hVlt
  filter_upwards [hcert] with N hcert
  dsimp only at hcert ⊢
  intro hprune
  obtain ⟨P, t, grading, C, σs, hP, hmem, hinj, hdisj, hsupp,
    hcomponent, hcount⟩ := hcert hprune
  refine ⟨C.card, ?_, hcount⟩
  exact TensorObj.Restrict.trans
    (mme_bigAdd_mono_restrict hcomponent)
    (TensorObj.Restrict.trans
      (mme_independent_blocks_form_direct_sum_restrict_enum_genDim
        grading C σs hmem hinj hdisj hsupp)
      hP)
