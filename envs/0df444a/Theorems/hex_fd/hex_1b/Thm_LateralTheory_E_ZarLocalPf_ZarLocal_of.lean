-- Prove2me | Theorems.hex_fd.hex_1b.Thm_LateralTheory_E_ZarLocalPf_ZarLocal_of
-- name    : LateralTheory.E.ZarLocalPf.ZarLocal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:58.625348+00:00
-- url     : https://prove2.me/theorems/fd1b9433-d4cc-52cc-bd1b-649f17f9c713
-- title:
--   Zar Local Pf: Zar Local of
-- statement:
--   The Zar Local Pf construction uses the Zar Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarLocalPf.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarLocalPf.lean#L20-L31

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ZarLocalPf

theorem LateralTheory.E.ZarLocalPf.ZarLocal_of (hSH : LocSH) (hD : LocDiag) : LateralTheory.E.t_E1Cut.ZarLocal := by sorry
