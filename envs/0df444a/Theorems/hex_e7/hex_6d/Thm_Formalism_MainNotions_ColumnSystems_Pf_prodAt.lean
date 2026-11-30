-- Prove2me | Theorems.hex_e7.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_prodAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.prodAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:32.121155+00:00
-- url     : https://prove2.me/theorems/e76d222f-fc21-5af7-85b6-15d6516dcfd3
-- title:
--   Pf: prod At
-- statement:
--   The Pf construction uses the prod At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L324-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockSupported.lean#L324-L329

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.prodAt (C0 CE1 CE2 : ℝ) : ProdAt C0 CE1 CE2 := by sorry
