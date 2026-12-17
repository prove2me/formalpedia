-- Prove2me | Theorems.hex_e8.hex_fe.Thm_MmsApsXos_mms_le_anyPriceDual
-- name    : MmsApsXos.mms_le_anyPriceDual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:27:22.051737+00:00
-- url     : https://prove2.me/theorems/e8fe607e-71cb-5d2f-b14a-b3cb427443b1
-- title:
--   The anyprice share dominates the maximin share
-- statement:
--   For a finite item set $S$, a real-valued set function $v$ and $n\ge1$ agents of equal entitlement,
--   $$
--   \mathrm{MMS}(S,v,1/n)\le\mathrm{APS}(S,v,1/n).
--   $$
--
--   This comparison lets one allocation guarantee expressed in terms of APS also serve as a guarantee for MMS at the same nonnegative approximation factor.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, https://arxiv.org/pdf/2605.08859v1, p. 4, comparison following Definition 1.3.

import Definitions.hex_17.hex_e4.Def_MmsApsXos_Shares
open Finset AnyPriceShare.Bidding

theorem MmsApsXos.mms_le_anyPriceDual {m n : ℕ} (hn : 0 < n) (v : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    LittleCharity.MMS.mms v n S ≤ anyPriceDual (1 / (n : ℝ)) v S := by sorry
