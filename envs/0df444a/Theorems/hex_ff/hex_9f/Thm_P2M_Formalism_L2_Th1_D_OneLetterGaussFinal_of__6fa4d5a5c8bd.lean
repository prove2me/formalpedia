-- Prove2me | Theorems.hex_ff.hex_9f.Thm_P2M_Formalism_L2_Th1_D_OneLetterGaussFinal_of__6fa4d5a5c8bd
-- name    : P2M_Formalism_L2_Th1_D_OneLetterGaussFinal_of__6fa4d5a5c8bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:30.913625+00:00
-- url     : https://prove2.me/theorems/ff9f1a70-ea2b-57b7-977a-f8af3f76d832
-- title:
--   P2 M Formalism L2 Th1 D One Letter Gauss Final of  6fa4d5a5c8bd: P2 M Formalism L2 Th1 D One Letter Gauss Final of  6fa4d5a5c8bd
-- statement:
--   The P2 M Formalism L2 Th1 D One Letter Gauss Final of  6fa4d5a5c8bd construction uses the P2 M Formalism L2 Th1 D One Letter Gauss Final of  6fa4d5a5c8bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussFinalOf.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussFinalOf.lean#L53-L59

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_cf.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_OneLetterGaussFinal
import Definitions.hex_df.hex_f1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussFinalOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)

theorem P2M_Formalism_L2_Th1_D_OneLetterGaussFinal_of__6fa4d5a5c8bd (hNR : Formalism.L2.Th1.CM.CM4 → NRCM) : OneLetterGaussFinal := by sorry

alias «Formalism».«L2».«Th1».«D».«OneLetterGaussFinal_of'» := P2M_Formalism_L2_Th1_D_OneLetterGaussFinal_of__6fa4d5a5c8bd
