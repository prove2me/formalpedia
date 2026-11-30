-- Prove2me | Theorems.hex_eb.hex_3d.Thm_GlobalTheory_KerStd_CofactorConverse_map_inVar
-- name    : GlobalTheory.KerStd.CofactorConverse.map_inVar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:50:54.786333+00:00
-- url     : https://prove2.me/theorems/eb3d4f34-6bf5-56cb-b806-0fbcfdee7655
-- title:
--   Cofactor Converse: map in Var
-- statement:
--   The Cofactor Converse construction uses the map in Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralOrbitSeries.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralOrbitSeries.lean#L79-L82

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Theorems.hex_3d.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_map_inVar
import Theorems.hex_e5.hex_e8.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_map_inVar
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_92.hex_df.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual2
import Theorems.hex_2f.hex_7a.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_subst_comb
import Theorems.hex_87.hex_55.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_zXY_eq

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
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.CofactorConverse
open Formalism.DworkPowerSeriesWeights (Integral mvExp entLog ZV)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open Formalism.L2.Th1.D
open Formalism.L2.Th1.D.Pair
open Formalism.L2.Th1.D.TranslateJetMomentLawAnyIdempotentLevel (pXY zXY_eq dual2 subst_comb)
open MvPowerSeries
variable {K0 K : Type} [Field K0] [Field K] {ι : Type} {d N0 N1 : ℕ} [NeZero d]

theorem GlobalTheory.KerStd.CofactorConverse.map_inVar {τ : Type} (j : K0 →+* K) (x : τ) (f : PowerSeries K0) :
    map j (at1 x f) = at1 x (PowerSeries.map j f) := by sorry
