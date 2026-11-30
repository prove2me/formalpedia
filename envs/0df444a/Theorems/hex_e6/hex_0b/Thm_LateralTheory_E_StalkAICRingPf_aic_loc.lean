-- Prove2me | Theorems.hex_e6.hex_0b.Thm_LateralTheory_E_StalkAICRingPf_aic_loc
-- name    : LateralTheory.E.StalkAICRingPf.aic_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:29:58.501748+00:00
-- url     : https://prove2.me/theorems/e60b40ab-c0fb-55a4-b976-975bb5b07ecb
-- title:
--   Stalk AICRing Pf: aic loc
-- statement:
--   The Stalk AICRing Pf construction uses the aic loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkAICRingPf.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkAICRingPf.lean#L8-L44

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_b1.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_StalkAICRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.StalkAICRingPf

theorem LateralTheory.E.StalkAICRingPf.aic_loc {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (hR : AIC R) : AIC S := by sorry
