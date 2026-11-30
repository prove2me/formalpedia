-- Prove2me | Theorems.hex_db.hex_8a.Thm_GlobalTheory_HTPair_isInv_algebraMap
-- name    : GlobalTheory.HTPair.isInv_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:13.437144+00:00
-- url     : https://prove2.me/theorems/db8a7426-284f-4d67-b8f8-6dfa867cb4e2
-- title:
--   HTPair: is Inv algebra Map
-- statement:
--   The HTPair construction uses the is Inv algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L139-L142

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective

theorem GlobalTheory.HTPair.isInv_algebraMap {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A]
    (Q : Subgroup (WithConv (A →ₐ[O] O))) (c : O) : IsInv Q (algebraMap O A c) := by sorry
