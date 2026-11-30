-- Prove2me | Theorems.hex_70.hex_c4.Thm_mme_released_recursive_level2_pen12
-- name    : mme_released_recursive_level2_pen12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-23T04:23:07.951379+00:00
-- url     : https://prove2.me/theorems/70c4c9fc-5052-4700-8df0-004b081faa2c
-- title:
--   Penalty bound for level-two regions 552 to 597
-- statement:
--   A uniform bound on the rational penalty expression for level-two regions 552 to 597.
--
--   For each region, the reference attached to a split is built from the same exponents that certify the
--   region's entropy, with the middle grade halved because a split weight is half its grade weight, and
--   with a negligible reference where the weight vanishes. The bound says the resulting rational
--   expression -- the total reference mass, minus two, plus the sum of squared weights over their
--   references -- is at most one part in fifty million, uniformly over these regions.
-- source:
--   Duan-Wu-Zhou fourth-power recursive construction (https://arxiv.org/html/2210.10173v5, section 7) combined with the More-Asymmetry regional extraction (https://arxiv.org/html/2404.16349v2, section 6). Exact finite or asymptotic-rate statement as written; no exponent claim.

import Mathlib
import Definitions.hex_9d.hex_9d.Def_mme_released_recursive_level2_penalty_data
import Definitions.hex_95.hex_57.Def_mme_released_recursive_level2_cert_data
import Definitions.hex_5b.hex_17.Def_mme_released_recursive_level2_split_data
import Definitions.hex_60.hex_61.Def_mme_released_recursive_stage_data
import Definitions.hex_5b.hex_46.Def_mme_recursive_yz_owned_filters
import Definitions.hex_13.hex_44.Def_mme_certified_entropy_rational_data
import Theorems.hex_75.hex_a0.Thm_mme_released_recursive_level2_marginals
import Theorems.hex_db.hex_da.Thm_mme_released_recursive_level2_penalty_tools

open BigOperators MME MME.RecursiveYZ MME.RecStage MME.Cert MME.L2Cert MME.RegionRate
  MME.RecursiveThinSplit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem mme_released_recursive_level2_pen12 : ∀ j : Fin 46,
    ((∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 ⟨552 + j.val, by omega⟩),
        qvalQ (fun t ↦ ∑ i, PE ⟨552 + j.val, by omega⟩ i (c.val i) t)) - 2 +
      ∑ c : RecursiveThinSplit.Split (2 * 2 ^ (1 - 1)) (parent2 ⟨552 + j.val, by omega⟩),
        (alphaQ ⟨552 + j.val, by omega⟩ c) ^ 2 /
          qvalQ (fun t ↦ ∑ i, PE ⟨552 + j.val, by omega⟩ i (c.val i) t)) ≤
      1/(5 * 10^7) := by sorry
