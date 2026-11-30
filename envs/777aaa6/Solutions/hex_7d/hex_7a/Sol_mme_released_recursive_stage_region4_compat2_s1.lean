-- Prove2me | solution 1 for mme_released_recursive_stage_region4_compat2_s1
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-29T04:12:30.815985+00:00
-- url     : https://prove2.me/submissions/d8fb0afe-00cb-458a-a73a-78a25a4b8828

import Mathlib
import Theorems.hex_57.hex_6a.Thm_mme_released_recursive_stage_region4_compat2_s1_h0
import Theorems.hex_c1.hex_59.Thm_mme_released_recursive_stage_region4_compat2_s1_h1
import Definitions.hex_60.hex_61.Def_mme_released_recursive_stage_data
import Definitions.hex_5b.hex_46.Def_mme_recursive_yz_owned_filters
import Definitions.hex_38.hex_a5.Def_mme_regional_split_entropy_data
import Definitions.hex_42.hex_1d.Def_mme_certified_entropy_bridge_data
import Definitions.hex_3b.hex_1a.Def_mme_certified_generic_ceiling_data
open BigOperators MME MME.RecursiveYZ MME.RecStage MME.Cert MME.RegionRate
  MME.RecursiveThinSplit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem split_sum {f : Fin 88 → ℝ} {S S0 S1 : Finset (Fin 88)} (h : S = S0 ∪ S1)
    (hd : Disjoint S0 S1) {B0 B1 B : ℝ} (h0 : ∑ a ∈ S0, f a ≤ B0) (h1 : ∑ a ∈ S1, f a ≤ B1)
    (hB : B0 + B1 ≤ B) : ∑ a ∈ S, f a ≤ B := by
  rw [h, Finset.sum_union hd]; linarith

theorem solution :
    ∑ a ∈ (({(44 : Fin 88), (45 : Fin 88), (46 : Fin 88), (47 : Fin 88), (48 : Fin 88), (49 : Fin 88), (50 : Fin 88), (51 : Fin 88), (52 : Fin 88), (53 : Fin 88), (54 : Fin 88), (55 : Fin 88), (56 : Fin 88), (57 : Fin 88), (58 : Fin 88), (59 : Fin 88), (60 : Fin 88), (61 : Fin 88), (62 : Fin 88), (63 : Fin 88), (64 : Fin 88), (65 : Fin 88), (66 : Fin 88), (67 : Fin 88), (68 : Fin 88), (69 : Fin 88), (70 : Fin 88), (71 : Fin 88), (72 : Fin 88), (73 : Fin 88), (74 : Fin 88), (75 : Fin 88), (76 : Fin 88), (77 : Fin 88), (78 : Fin 88), (79 : Fin 88), (80 : Fin 88), (81 : Fin 88), (82 : Fin 88), (83 : Fin 88), (84 : Fin 88), (85 : Fin 88), (86 : Fin 88), (87 : Fin 88)}) : Finset (Fin 88)),
        ((∑ b : Split (2 * 2 ^ (2 - 1)) (parent3 4 a),
            if yzBoundary 1 (⟨a, b⟩ : Cell (2 * 2 ^ (2 - 1)) 88 (parent3 4)) then
              ((∑ w, mu3 4 2 ⟨a, b⟩ w : ℕ) : ℝ) *
                entropy (fun w ↦ ((normQ (mu3 4 2 ⟨a, b⟩) w : ℚ) : ℝ))
            else 0)
          + ∑ j : Fin (2 * 2 ^ (2 - 1) + 1),
              ((∑ w, partCount (yzBoundary 1) (modeGroup (yzMode 1)) (mu3 4 2) (Sum.inr (a, j)) w : ℕ) : ℝ) *
                entropy (fun w ↦ ((freqQ (partCount (yzBoundary 1) (modeGroup (yzMode 1)) (mu3 4 2)) (Sum.inr (a, j)) w : ℚ) : ℝ))) ≤
      ((409924159536061584945856197505488627240933728009527799141690928401000000000000000000000000 : ℕ) : ℝ)/10^30 := by
  exact split_sum (by decide) (by decide) mme_released_recursive_stage_region4_compat2_s1_h0 mme_released_recursive_stage_region4_compat2_s1_h1 (by norm_num)

