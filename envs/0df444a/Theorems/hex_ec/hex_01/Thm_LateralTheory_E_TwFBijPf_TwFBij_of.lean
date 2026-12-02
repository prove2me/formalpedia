-- Prove2me | Theorems.hex_ec.hex_01.Thm_LateralTheory_E_TwFBijPf_TwFBij_of
-- name    : LateralTheory.E.TwFBijPf.TwFBij_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:12.031168+00:00
-- url     : https://prove2.me/theorems/ec018504-3c30-566e-b4b3-e099d613ce98
-- title:
--   Tw FBij Pf: Tw FBij of
-- statement:
--   The Tw FBij Pf construction uses the Tw FBij of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L178-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L178-L190

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_3f.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_TwFBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.TwFBijPf

theorem LateralTheory.E.TwFBijPf.TwFBij_of : LateralTheory.E.SHEqvPf.TwFBij := by sorry
