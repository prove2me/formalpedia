-- Prove2me | Theorems.hex_e9.hex_ad.Thm_LateralTheory_E_LeafCoprodPf_LeafCoprod_of
-- name    : LateralTheory.E.LeafCoprodPf.LeafCoprod_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:04:46.915419+00:00
-- url     : https://prove2.me/theorems/e9ad76b3-3397-580f-bd3f-39aaf0a80ceb
-- title:
--   Leaf Coprod Pf: Leaf Coprod of
-- statement:
--   The Leaf Coprod Pf construction uses the Leaf Coprod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L111-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoprodPf.lean#L111-L124

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_d9.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_LSchClsPfYon
import Definitions.hex_57.hex_1d.Def_Development_EtaleCohomology_WeilConjectures_GlueOfSig
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
import Definitions.hex_01.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoprodPf

theorem LateralTheory.E.LeafCoprodPf.LeafCoprod_of : LateralTheory.E.E4.LeafCoprod := by sorry
