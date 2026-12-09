-- Prove2me | Theorems.hex_f9.hex_78.Thm_P2M_GlobalTheory_ShortModelTheta_ips__d4cddd08213d
-- name    : P2M_GlobalTheory_ShortModelTheta_ips__d4cddd08213d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:15:22.967252+00:00
-- url     : https://prove2.me/theorems/f978e416-6b65-57da-a7fe-95825006de4b
-- title:
--   P2 M Global Theory Short Model Theta ips  d4cddd08213d: P2 M Global Theory Short Model Theta ips  d4cddd08213d
-- statement:
--   The P2 M Global Theory Short Model Theta ips  d4cddd08213d construction uses the P2 M Global Theory Short Model Theta ips  d4cddd08213d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaUnitFunctionShortModelIntegral.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaUnitFunctionShortModelIntegral.lean#L30-L31

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_8b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaUnitFunctionShortModelIntegral
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6f.hex_10.Thm_GlobalTheory_CurveDictionary_lgF_eq_logF
import Theorems.hex_fb.hex_fe.Thm_P2M_GlobalTheory_CurveDictionary_cc_lgF__58ac811d7bca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortModelTheta
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D
open Formalism.MainNotions.GL3Theta (G1)
open Formalism.L2.G.Pend (k0ToC wToC LTIso epOf)
open Formalism.InvariantFactorPaths.G7 (lgF)
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.L2.KerInert.BeCob (eLT vLT ThetaTie ShortIso)
open GlobalTheory.CurveDictionary (cc_lgF' lgF_eq_logF)
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem P2M_GlobalTheory_ShortModelTheta_ips__d4cddd08213d {f : PowerSeries K} (hf : Integral (f : MvPowerSeries Unit K)) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ 1 := by sorry

alias «GlobalTheory».«ShortModelTheta».«ips'» := P2M_GlobalTheory_ShortModelTheta_ips__d4cddd08213d
