-- Prove2me | solution 1 for mme_released_recursive_stage_region5_rate_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-24T15:54:51.595866+00:00
-- url     : https://prove2.me/submissions/857cf265-9471-4f5b-8864-6fc36fb6282e

import Mathlib
import Definitions.hex_60.hex_61.Def_mme_released_recursive_stage_data
import Definitions.hex_5b.hex_46.Def_mme_recursive_yz_owned_filters
import Definitions.hex_38.hex_a5.Def_mme_regional_split_entropy_data
import Definitions.hex_42.hex_1d.Def_mme_certified_entropy_bridge_data
import Definitions.hex_3b.hex_1a.Def_mme_certified_generic_ceiling_data
import Theorems.hex_c4.hex_e2.Thm_mme_certified_entropy_bridge
import Theorems.hex_95.hex_16.Thm_mme_certified_potential_ceiling
import Theorems.hex_4a.hex_a0.Thm_mme_certified_rate_entry
import Theorems.hex_d5.hex_1f.Thm_mme_released_recursive_stage_region5_coarse_floor
import Theorems.hex_66.hex_d2.Thm_mme_released_recursive_stage_region5_penalty_ceil
import Theorems.hex_2b.hex_87.Thm_mme_released_recursive_stage_region5_mix1_floor
import Theorems.hex_1f.hex_f2.Thm_mme_released_recursive_stage_region5_mix2_floor
import Theorems.hex_18.hex_07.Thm_mme_released_recursive_stage_region5_compat1_s0_h0
import Theorems.hex_e8.hex_1e.Thm_mme_released_recursive_stage_region5_compat1_s0_h1
import Theorems.hex_e8.hex_95.Thm_mme_released_recursive_stage_region5_compat1_s1_h0
import Theorems.hex_ad.hex_a9.Thm_mme_released_recursive_stage_region5_compat1_s1_h1
import Theorems.hex_82.hex_df.Thm_mme_released_recursive_stage_region5_compat2_s0_h0
import Theorems.hex_1b.hex_66.Thm_mme_released_recursive_stage_region5_compat2_s0_h1
import Theorems.hex_75.hex_68.Thm_mme_released_recursive_stage_region5_compat2_s1_h0
import Theorems.hex_55.hex_e4.Thm_mme_released_recursive_stage_region5_compat2_s1_h1
open BigOperators MME MME.RecursiveYZ MME.RecStage MME.Cert MME.RegionRate
  MME.RecursiveThinSplit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem solution :
    ((122930062052 * 6 * 10 ^ 48 : ℕ) : ℝ) <
      regionalRate (htotal3 5) (n3 5) (m3 5) (mu3 5) := by
  refine mme_certified_rate_entry.{0}.2 (htotal3 5) (n3 5) (m3 5) (mu3 5) _
    ?_ ?_ ?_
  · -- the X arm
    have hnum : ((122930062052 * 6 * 10 ^ 48 : ℕ) : ℝ) <
        ((737581360296765050632407220698715100754686381400609577000000000000000000000000000000000000 : ℕ) : ℝ)/10^30 - ((801384254562715741412940581280084764862132117648000000000000000000000000000000000000 : ℕ) : ℝ)/10^30 := by
      norm_num
    exact lt_of_lt_of_le hnum
      (sub_le_sub mme_released_recursive_stage_region5_coarse_floor
        mme_released_recursive_stage_region5_penalty_ceil)
  · -- the Y arm
    have hdec : compatibilityPotential 0 (mu3 5 1) =
        ∑ a : Fin 88, ((∑ b : Split (2 * 2 ^ (2 - 1)) (parent3 5 a),
            if yzBoundary 0 (⟨a, b⟩ : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 5)) then
              ((∑ w, mu3 5 1 ⟨a, b⟩ w : ℕ) : ℝ) *
                entropy (fun w ↦ ((normQ (mu3 5 1 ⟨a, b⟩) w : ℚ) : ℝ))
            else 0)
          + ∑ j : Fin (2 * 2 ^ (2 - 1) + 1),
              ((∑ w, partCount (yzBoundary 0) (modeGroup (yzMode 0)) (mu3 5 1) (Sum.inr (a, j)) w : ℕ) : ℝ) *
                entropy (fun w ↦ ((freqQ (partCount (yzBoundary 0) (modeGroup (yzMode 0)) (mu3 5 1)) (Sum.inr (a, j)) w : ℚ) : ℝ))) := by
      show RegionRealization.potential (partCount (yzBoundary 0) (modeGroup (yzMode 0)) (mu3 5 1)) = _
      rw [mme_certified_entropy_bridge.{0, 0}.2.1 (partCount (yzBoundary 0) (modeGroup (yzMode 0)) (mu3 5 1)), Fintype.sum_sum_type,
        Finset.sum_add_distrib]
      congr 1
      · have hmid : (∑ c : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 5),
            if yzBoundary 0 c then
              ((∑ w, mu3 5 1 c w : ℕ) : ℝ) *
                entropy (fun w ↦ ((normQ (mu3 5 1 c) w : ℚ) : ℝ))
            else 0) =
            ∑ x : Fin 88, ∑ b : Split (2 * 2 ^ (2 - 1)) (parent3 5 x),
              if yzBoundary 0 (⟨x, b⟩ : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 5)) then
                ((∑ w, mu3 5 1 ⟨x, b⟩ w : ℕ) : ℝ) *
                  entropy (fun w ↦ ((normQ (mu3 5 1 ⟨x, b⟩) w : ℚ) : ℝ))
              else 0 := by
          rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
        refine Eq.trans ?_ hmid
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (fun c ↦ by simp) (fun c ↦
          ((∑ w, mu3 5 1 c w : ℕ) : ℝ) *
            entropy (fun w ↦ ((normQ (mu3 5 1 c) w : ℚ) : ℝ)))).symm
      · rw [Fintype.sum_prod_type]
    have hsplit : (Finset.univ : Finset (Fin 88)) = (({(0 : Fin 88), (1 : Fin 88), (2 : Fin 88), (3 : Fin 88), (4 : Fin 88), (5 : Fin 88), (6 : Fin 88), (7 : Fin 88), (8 : Fin 88), (9 : Fin 88), (10 : Fin 88), (11 : Fin 88), (12 : Fin 88), (13 : Fin 88), (14 : Fin 88), (15 : Fin 88), (16 : Fin 88), (17 : Fin 88), (18 : Fin 88), (19 : Fin 88), (20 : Fin 88), (21 : Fin 88)} : Finset (Fin 88)) ∪ ({(22 : Fin 88), (23 : Fin 88), (24 : Fin 88), (25 : Fin 88), (26 : Fin 88), (27 : Fin 88), (28 : Fin 88), (29 : Fin 88), (30 : Fin 88), (31 : Fin 88), (32 : Fin 88), (33 : Fin 88), (34 : Fin 88), (35 : Fin 88), (36 : Fin 88), (37 : Fin 88), (38 : Fin 88), (39 : Fin 88), (40 : Fin 88), (41 : Fin 88), (42 : Fin 88), (43 : Fin 88)} : Finset (Fin 88))) ∪ (({(44 : Fin 88), (45 : Fin 88), (46 : Fin 88), (47 : Fin 88), (48 : Fin 88), (49 : Fin 88), (50 : Fin 88), (51 : Fin 88), (52 : Fin 88), (53 : Fin 88), (54 : Fin 88), (55 : Fin 88), (56 : Fin 88), (57 : Fin 88), (58 : Fin 88), (59 : Fin 88), (60 : Fin 88), (61 : Fin 88), (62 : Fin 88), (63 : Fin 88), (64 : Fin 88), (65 : Fin 88)} : Finset (Fin 88)) ∪ ({(66 : Fin 88), (67 : Fin 88), (68 : Fin 88), (69 : Fin 88), (70 : Fin 88), (71 : Fin 88), (72 : Fin 88), (73 : Fin 88), (74 : Fin 88), (75 : Fin 88), (76 : Fin 88), (77 : Fin 88), (78 : Fin 88), (79 : Fin 88), (80 : Fin 88), (81 : Fin 88), (82 : Fin 88), (83 : Fin 88), (84 : Fin 88), (85 : Fin 88), (86 : Fin 88), (87 : Fin 88)} : Finset (Fin 88))) := by
      decide +kernel
    have hK : compatibilityPotential 0 (mu3 5 1) ≤ ((782185550702355078038068078730361661862417164566001021357615471831000000000000000000000000 : ℕ) : ℝ)/10^30 := by
      rw [hdec, hsplit, Finset.sum_union (by decide +kernel),
        Finset.sum_union (by decide +kernel), Finset.sum_union (by decide +kernel)]
      refine le_trans (add_le_add
        (add_le_add mme_released_recursive_stage_region5_compat1_s0_h0
          mme_released_recursive_stage_region5_compat1_s0_h1)
        (add_le_add mme_released_recursive_stage_region5_compat1_s1_h0
          mme_released_recursive_stage_region5_compat1_s1_h1)) (le_of_eq ?_)
      push_cast
      ring
    have hnum : ((122930062052 * 6 * 10 ^ 48 : ℕ) : ℝ) <
        ((1519766520261168394522322572757774052354619931587287537000000000000000000000000000000000000 : ℕ) : ℝ)/10^30 - ((782185550702355078038068078730361661862417164566001021357615471831000000000000000000000000 : ℕ) : ℝ)/10^30 := by
      norm_num
    exact lt_of_lt_of_le hnum
      (sub_le_sub mme_released_recursive_stage_region5_mix1_floor hK)
  · -- the Z arm
    have hdec : compatibilityPotential 1 (mu3 5 2) =
        ∑ a : Fin 88, ((∑ b : Split (2 * 2 ^ (2 - 1)) (parent3 5 a),
            if yzBoundary 1 (⟨a, b⟩ : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 5)) then
              ((∑ w, mu3 5 2 ⟨a, b⟩ w : ℕ) : ℝ) *
                entropy (fun w ↦ ((normQ (mu3 5 2 ⟨a, b⟩) w : ℚ) : ℝ))
            else 0)
          + ∑ j : Fin (2 * 2 ^ (2 - 1) + 1),
              ((∑ w, partCount (yzBoundary 1) (modeGroup (yzMode 1)) (mu3 5 2) (Sum.inr (a, j)) w : ℕ) : ℝ) *
                entropy (fun w ↦ ((freqQ (partCount (yzBoundary 1) (modeGroup (yzMode 1)) (mu3 5 2)) (Sum.inr (a, j)) w : ℚ) : ℝ))) := by
      show RegionRealization.potential (partCount (yzBoundary 1) (modeGroup (yzMode 1)) (mu3 5 2)) = _
      rw [mme_certified_entropy_bridge.{0, 0}.2.1 (partCount (yzBoundary 1) (modeGroup (yzMode 1)) (mu3 5 2)), Fintype.sum_sum_type,
        Finset.sum_add_distrib]
      congr 1
      · have hmid : (∑ c : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 5),
            if yzBoundary 1 c then
              ((∑ w, mu3 5 2 c w : ℕ) : ℝ) *
                entropy (fun w ↦ ((normQ (mu3 5 2 c) w : ℚ) : ℝ))
            else 0) =
            ∑ x : Fin 88, ∑ b : Split (2 * 2 ^ (2 - 1)) (parent3 5 x),
              if yzBoundary 1 (⟨x, b⟩ : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 5)) then
                ((∑ w, mu3 5 2 ⟨x, b⟩ w : ℕ) : ℝ) *
                  entropy (fun w ↦ ((normQ (mu3 5 2 ⟨x, b⟩) w : ℚ) : ℝ))
              else 0 := by
          rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
        refine Eq.trans ?_ hmid
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (fun c ↦ by simp) (fun c ↦
          ((∑ w, mu3 5 2 c w : ℕ) : ℝ) *
            entropy (fun w ↦ ((normQ (mu3 5 2 c) w : ℚ) : ℝ)))).symm
      · rw [Fintype.sum_prod_type]
    have hsplit : (Finset.univ : Finset (Fin 88)) = (({(0 : Fin 88), (1 : Fin 88), (2 : Fin 88), (3 : Fin 88), (4 : Fin 88), (5 : Fin 88), (6 : Fin 88), (7 : Fin 88), (8 : Fin 88), (9 : Fin 88), (10 : Fin 88), (11 : Fin 88), (12 : Fin 88), (13 : Fin 88), (14 : Fin 88), (15 : Fin 88), (16 : Fin 88), (17 : Fin 88), (18 : Fin 88), (19 : Fin 88), (20 : Fin 88), (21 : Fin 88)} : Finset (Fin 88)) ∪ ({(22 : Fin 88), (23 : Fin 88), (24 : Fin 88), (25 : Fin 88), (26 : Fin 88), (27 : Fin 88), (28 : Fin 88), (29 : Fin 88), (30 : Fin 88), (31 : Fin 88), (32 : Fin 88), (33 : Fin 88), (34 : Fin 88), (35 : Fin 88), (36 : Fin 88), (37 : Fin 88), (38 : Fin 88), (39 : Fin 88), (40 : Fin 88), (41 : Fin 88), (42 : Fin 88), (43 : Fin 88)} : Finset (Fin 88))) ∪ (({(44 : Fin 88), (45 : Fin 88), (46 : Fin 88), (47 : Fin 88), (48 : Fin 88), (49 : Fin 88), (50 : Fin 88), (51 : Fin 88), (52 : Fin 88), (53 : Fin 88), (54 : Fin 88), (55 : Fin 88), (56 : Fin 88), (57 : Fin 88), (58 : Fin 88), (59 : Fin 88), (60 : Fin 88), (61 : Fin 88), (62 : Fin 88), (63 : Fin 88), (64 : Fin 88), (65 : Fin 88)} : Finset (Fin 88)) ∪ ({(66 : Fin 88), (67 : Fin 88), (68 : Fin 88), (69 : Fin 88), (70 : Fin 88), (71 : Fin 88), (72 : Fin 88), (73 : Fin 88), (74 : Fin 88), (75 : Fin 88), (76 : Fin 88), (77 : Fin 88), (78 : Fin 88), (79 : Fin 88), (80 : Fin 88), (81 : Fin 88), (82 : Fin 88), (83 : Fin 88), (84 : Fin 88), (85 : Fin 88), (86 : Fin 88), (87 : Fin 88)} : Finset (Fin 88))) := by
      decide +kernel
    have hK : compatibilityPotential 1 (mu3 5 2) ≤ ((734682584426998827897580491537814098250555469898075073048992486855000000000000000000000000 : ℕ) : ℝ)/10^30 := by
      rw [hdec, hsplit, Finset.sum_union (by decide +kernel),
        Finset.sum_union (by decide +kernel), Finset.sum_union (by decide +kernel)]
      refine le_trans (add_le_add
        (add_le_add mme_released_recursive_stage_region5_compat2_s0_h0
          mme_released_recursive_stage_region5_compat2_s0_h1)
        (add_le_add mme_released_recursive_stage_region5_compat2_s1_h0
          mme_released_recursive_stage_region5_compat2_s1_h1)) (le_of_eq ?_)
      push_cast
      ring
    have hnum : ((122930062052 * 6 * 10 ^ 48 : ℕ) : ℝ) <
        ((1472263554789111344856518208994567457024385863530969247000000000000000000000000000000000000 : ℕ) : ℝ)/10^30 - ((734682584426998827897580491537814098250555469898075073048992486855000000000000000000000000 : ℕ) : ℝ)/10^30 := by
      norm_num
    exact lt_of_lt_of_le hnum
      (sub_le_sub mme_released_recursive_stage_region5_mix2_floor hK)
