-- Prove2me | Theorems.hex_f6.hex_b8.Thm_LateralTheory_E_ContAffPf_ContAff_of
-- name    : LateralTheory.E.ContAffPf.ContAff_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:14.082029+00:00
-- url     : https://prove2.me/theorems/f6b88505-1474-5173-801d-5e95af7e3615
-- title:
--   Cont Aff Pf: Cont Aff of
-- statement:
--   The Cont Aff Pf construction uses the Cont Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContAffPf.lean#L61-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ContAffPf.lean#L61-L86

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_77.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_ContAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf
open LateralTheory LateralTheory.E LateralTheory.E.ContAffPf

theorem LateralTheory.E.ContAffPf.ContAff_of : ContAff := by sorry
