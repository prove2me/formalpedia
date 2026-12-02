-- Prove2me | Theorems.hex_ee.hex_2f.Thm_LateralTheory_E_CoprodPf_Coprod_of
-- name    : LateralTheory.E.CoprodPf.Coprod_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:45.684847+00:00
-- url     : https://prove2.me/theorems/ee2f5742-9102-5e99-ab83-a28306f46cd9
-- title:
--   Coprod Pf: Coprod of
-- statement:
--   The Coprod Pf construction uses the Coprod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoprodPf.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoprodPf.lean#L18-L21

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CoprodPf

theorem LateralTheory.E.CoprodPf.Coprod_of (h1 : FreeCoprod) (h2 : ChainsDiscCoprod) (h3 : HKCoprod) : LateralTheory.E.t_E3Cut.Coprod := by sorry
