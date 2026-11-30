-- Prove2me | solution 1 for mme_released_recursive_level2_pen11
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-29T07:36:26.606989+00:00
-- url     : https://prove2.me/submissions/daddd6c9-0450-4f65-a667-c0521dd72180

import Mathlib
import Definitions.hex_9d.hex_9d.Def_mme_released_recursive_level2_penalty_data
import Definitions.hex_95.hex_57.Def_mme_released_recursive_level2_cert_data
import Definitions.hex_5b.hex_17.Def_mme_released_recursive_level2_split_data
import Definitions.hex_60.hex_61.Def_mme_released_recursive_stage_data
import Definitions.hex_5b.hex_46.Def_mme_recursive_yz_owned_filters
import Definitions.hex_13.hex_44.Def_mme_certified_entropy_rational_data
import Theorems.hex_75.hex_a0.Thm_mme_released_recursive_level2_marginals
import Theorems.hex_db.hex_da.Thm_mme_released_recursive_level2_penalty_tools
import Theorems.hex_65.hex_21.Thm_mme_released_recursive_level2_pen11a
import Theorems.hex_54.hex_80.Thm_mme_released_recursive_level2_pen11b

open BigOperators MME MME.RecursiveYZ MME.RecStage MME.Cert MME.L2Cert MME.RegionRate
  MME.RecursiveThinSplit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000



theorem solution : ∀ j : Fin 46,
    ((∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 ⟨506 + j.val, by omega⟩),
        qvalQ (fun t ↦ ∑ i, PE ⟨506 + j.val, by omega⟩ i (c.val i) t)) - 2 +
      ∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 ⟨506 + j.val, by omega⟩),
        (alphaQ ⟨506 + j.val, by omega⟩ c) ^ 2 /
          qvalQ (fun t ↦ ∑ i, PE ⟨506 + j.val, by omega⟩ i (c.val i) t)) ≤
      1/(5 * 10^7) := by
  intro j
  have hP : ∀ k k' : Fin 1104, k = k' → (fun k : Fin 1104 => ((∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 k),
        qvalQ (fun t ↦ ∑ i, PE k i (c.val i) t)) - 2 +
      ∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 k),
        (alphaQ k c) ^ 2 /
          qvalQ (fun t ↦ ∑ i, PE k i (c.val i) t)) ≤
      1/(5 * 10^7)) k → (fun k : Fin 1104 => ((∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 k),
        qvalQ (fun t ↦ ∑ i, PE k i (c.val i) t)) - 2 +
      ∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 k),
        (alphaQ k c) ^ 2 /
          qvalQ (fun t ↦ ∑ i, PE k i (c.val i) t)) ≤
      1/(5 * 10^7)) k' := by
    intro k k' hkk h; subst hkk; exact h
  by_cases h : j.val < 23
  · exact mme_released_recursive_level2_pen11a ⟨j.val, h⟩
  · exact hP ⟨529 + (j.val - 23), by omega⟩ ⟨506 + j.val, by omega⟩ (Fin.ext (by simp only; omega)) (mme_released_recursive_level2_pen11b ⟨j.val - 23, by omega⟩)
