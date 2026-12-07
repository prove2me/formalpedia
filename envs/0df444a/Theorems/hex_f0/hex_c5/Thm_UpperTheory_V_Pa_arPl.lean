-- Prove2me | Theorems.hex_f0.hex_c5.Thm_UpperTheory_V_Pa_arPl
-- name    : UpperTheory.V.Pa.arPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:48.462064+00:00
-- url     : https://prove2.me/theorems/f0c52b75-21ae-59cd-9b05-f76d1075b01b
-- title:
--   Pa: ar Pl
-- statement:
--   The Pa construction uses the ar Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AutomorphicDetection/ArPl.lean#L13-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AutomorphicDetection/ArPl.lean#L13-L179

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_7d.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PhiGS
import Definitions.hex_61.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PhiDec
import Definitions.hex_a3.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_FrSNormal
import Definitions.hex_7f.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_HomBound
import Definitions.hex_17.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_LevUp
import Definitions.hex_fa.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_StarSingle
import Definitions.hex_a6.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_ChebFam
import Definitions.hex_81.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_PLNormal
import Definitions.hex_b7.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_ArPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.arPl : ArPl := by sorry
