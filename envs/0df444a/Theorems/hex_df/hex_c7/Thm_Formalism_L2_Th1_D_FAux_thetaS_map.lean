-- Prove2me | Theorems.hex_df.hex_c7.Thm_Formalism_L2_Th1_D_FAux_thetaS_map
-- name    : Formalism.L2.Th1.D.FAux.thetaS_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:56:49.135741+00:00
-- url     : https://prove2.me/theorems/dfc7438d-267b-425f-985a-192343a73387
-- title:
--   FAux: theta S map
-- statement:
--   The FAux construction uses the theta S map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ComplexMultiplicationFieldData.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/ComplexMultiplicationFieldData.lean#L111-L115

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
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
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cW wpNum wpDen uSer)
open Formalism.L2.Th1.D.FAux
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
variable [CharZero K] [CharZero K']

theorem Formalism.L2.Th1.D.FAux.thetaS_map {l : ℕ} (hl : 2 ≤ l) (g2 g3 ε : K) :
    PowerSeries.map φ (thetaS l g2 g3 ε) = thetaS l (φ g2) (φ g3) (φ ε) := by sorry
