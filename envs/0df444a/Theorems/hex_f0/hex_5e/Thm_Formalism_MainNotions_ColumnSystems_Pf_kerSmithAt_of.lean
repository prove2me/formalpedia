-- Prove2me | Theorems.hex_f0.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_kerSmithAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kerSmithAt_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:42.554176+00:00
-- url     : https://prove2.me/theorems/f05ec536-4ba7-5543-8efe-4fe1068c8ff1
-- title:
--   Pf: ker Smith At of
-- statement:
--   The Pf construction uses the ker Smith At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L319-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L319-L323

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.kerSmithAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ}
    (h : BilinAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : KerSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by sorry
