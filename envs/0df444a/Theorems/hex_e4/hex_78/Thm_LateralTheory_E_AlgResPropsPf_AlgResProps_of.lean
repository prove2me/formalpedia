-- Prove2me | Theorems.hex_e4.hex_78.Thm_LateralTheory_E_AlgResPropsPf_AlgResProps_of
-- name    : LateralTheory.E.AlgResPropsPf.AlgResProps_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:45.730303+00:00
-- url     : https://prove2.me/theorems/e4786382-c644-53d5-a80c-7b8749fc1914
-- title:
--   Alg Res Props Pf: Alg Res Props of
-- statement:
--   The Alg Res Props Pf construction uses the Alg Res Props of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AlgResPropsPf.lean#L46-L48

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.AlgResPropsPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.AlgResPropsPf.AlgResProps_of (h1 : Comp) (h2 : Push) (h3 : EtAlg) : LateralTheory.E.t_E3Cut.AlgResProps := by sorry
