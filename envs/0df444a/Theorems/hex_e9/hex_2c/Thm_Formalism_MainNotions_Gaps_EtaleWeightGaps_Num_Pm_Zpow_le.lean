-- Prove2me | Theorems.hex_e9.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Pm_Zpow_le
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm.Zpow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:23.438882+00:00
-- url     : https://prove2.me/theorems/e92c748a-2c1a-53a1-bf97-1f92b2259e93
-- title:
--   Pm: Zpow le
-- statement:
--   The Pm construction uses the Zpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PolyConstantLeZBasePowFour.lean#L262-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PolyConstantLeZBasePowFour.lean#L262-L262

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_3c.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_TwoFmLeRdE
import Definitions.hex_ca.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_CondLam
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm.Zpow_le (L : SizeData₂ D) {a n : ℕ} (h : a ≤ n) : zBase L ^ a ≤ zBase L ^ n := by sorry
