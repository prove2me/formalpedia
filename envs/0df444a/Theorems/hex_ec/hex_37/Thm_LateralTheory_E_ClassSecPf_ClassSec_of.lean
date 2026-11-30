-- Prove2me | Theorems.hex_ec.hex_37.Thm_LateralTheory_E_ClassSecPf_ClassSec_of
-- name    : LateralTheory.E.ClassSecPf.ClassSec_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:56:45.471191+00:00
-- url     : https://prove2.me/theorems/ec3717ed-4e7c-4268-8b9a-262b0c64a5cf
-- title:
--   Class Sec Pf: Class Sec of
-- statement:
--   The Class Sec Pf construction uses the Class Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClassSecPf.lean#L129-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClassSecPf.lean#L129-L129

import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB
import Definitions.hex_06.hex_ba.Def_Development_EtaleCohomology_EtaleSheaves_ClassSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.ClassSecPf

theorem LateralTheory.E.ClassSecPf.ClassSec_of : LateralTheory.E.LocSecPfB.ClassSec := by sorry
