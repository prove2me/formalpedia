-- Prove2me | Theorems.hex_e2.hex_1f.Thm_LateralTheory_E_LeafCokIsoPf_LeafCokIso_of
-- name    : LateralTheory.E.LeafCokIsoPf.LeafCokIso_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:36.364558+00:00
-- url     : https://prove2.me/theorems/e21f0419-9618-4279-93d7-0a0dc0d21794
-- title:
--   Leaf Cok Iso Pf: Leaf Cok Iso of
-- statement:
--   The Leaf Cok Iso Pf construction uses the Leaf Cok Iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCokIsoPf.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCokIsoPf.lean#L45-L47

import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Definitions.hex_7e.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafCokIsoPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCokIsoPf
open GlobalTheory.EtC

theorem LateralTheory.E.LeafCokIsoPf.LeafCokIso_of : LateralTheory.E.LeafExcPf.LeafCokIso := by sorry
