-- Prove2me | Theorems.hex_68.hex_ce.Thm_mme_released_recursive_level3_mixture155
-- name    : mme_released_recursive_level3_mixture155
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-23T19:20:54.791218+00:00
-- url     : https://prove2.me/theorems/68ce2b68-10eb-45b8-8c33-1ae7e74a3425
-- title:
--   Mixture entropy floors for regions 87 to 87 of level-three band 5
-- statement:
--   A rational lower bound on the mixture entropy of 1 region-and-mode pairs of
--   level-three band 5, covering regions 87 to 87.
--
--   The mixture distribution of a region spreads over pairs of parent words. The bound is the floor a
--   table of small-prime references assigns to that distribution, corrected by certified logarithm
--   enclosures, and it is stated only over the word pairs the distribution actually charges.
-- source:
--   Duan-Wu-Zhou fourth-power recursive construction (https://arxiv.org/html/2210.10173v5, section 7) combined with the More-Asymmetry regional extraction (https://arxiv.org/html/2404.16349v2, section 6). Exact finite or asymptotic-rate statement as written; no exponent claim.

import Mathlib
import Definitions.hex_60.hex_61.Def_mme_released_recursive_stage_data
import Definitions.hex_5b.hex_46.Def_mme_recursive_yz_owned_filters
import Definitions.hex_38.hex_a5.Def_mme_regional_split_entropy_data
import Definitions.hex_42.hex_1d.Def_mme_certified_entropy_bridge_data
import Definitions.hex_71.hex_a0.Def_mme_certified_generic_floor_data
import Theorems.hex_8c.hex_18.Thm_mme_certified_floor_support
import Theorems.hex_eb.hex_0e.Thm_mme_certified_mixture_support
open BigOperators MME MME.RecursiveYZ MME.RecStage MME.Cert MME.RegionRate
  MME.RecursiveThinSplit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem mme_released_recursive_level3_mixture155 :
    ((1765876373869647491657830900952 : ℚ)/10^30 ≤
      regFloorG (mixQ (htotal3 5) (n3 5) (m3 5) (mu3 5 2) (87 : Fin 88))
        (fun (w : (Fin 2 → CompleteSplit.CompleteWord 2)) (k : Fin 4) => if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 26 then (if k.val = 0 then (-16 : Int) else if k.val = 1 then -3 else if k.val = 2 then 6 else -5) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 44 then (if k.val = 0 then (7 : Int) else if k.val = 1 then -7 else if k.val = 2 then -2 else 2) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 50 then (if k.val = 0 then (13 : Int) else if k.val = 1 then -5 else if k.val = 2 then -2 else -1) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 52 then (if k.val = 0 then (13 : Int) else if k.val = 1 then -5 else if k.val = 2 then -2 else -1) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 62 then (if k.val = 0 then (-16 : Int) else if k.val = 1 then -3 else if k.val = 2 then 6 else -5) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 68 then (if k.val = 0 then (13 : Int) else if k.val = 1 then -5 else if k.val = 2 then -2 else -1) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 70 then (if k.val = 0 then (13 : Int) else if k.val = 1 then -5 else if k.val = 2 then -2 else -1) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 74 then (if k.val = 0 then (-16 : Int) else if k.val = 1 then -3 else if k.val = 2 then 6 else -5) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 76 then (if k.val = 0 then (7 : Int) else if k.val = 1 then -7 else if k.val = 2 then -2 else 2) else if (3 * (w 0 0).val + (w 0 1).val) * 9 + (3 * (w 1 0).val + (w 1 1).val) = 78 then (if k.val = 0 then (-16 : Int) else if k.val = 1 then -3 else if k.val = 2 then 6 else -5) else (if k.val = 0 then (0 : Int) else if k.val = 1 then 0 else if k.val = 2 then 0 else 0))) := by sorry
