-- Prove2me | Theorems.hex_e1.hex_fc.Thm_LateralTheory_E_BaseAICPf_BaseAIC_of
-- name    : LateralTheory.E.BaseAICPf.BaseAIC_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:14.199163+00:00
-- url     : https://prove2.me/theorems/e1fc112d-b9ca-59f3-8c40-e7206c23344a
-- title:
--   Base AICPf: Base AIC of
-- statement:
--   The Base AICPf construction uses the Base AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgebraicIntegralClosure.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgebraicIntegralClosure.lean#L84-L87

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_bd.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_AICOpenPf
import Definitions.hex_dd.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure_AicLoc
import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial LateralTheory.E.t_E2Cut LateralTheory.E.AICOpenPf
open LateralTheory LateralTheory.E LateralTheory.E.BaseAICPf

theorem LateralTheory.E.BaseAICPf.BaseAIC_of (h1 : BaseInt) (h2 : BaseLoc) : LateralTheory.E.FibreEqvPf.BaseAIC := by sorry
