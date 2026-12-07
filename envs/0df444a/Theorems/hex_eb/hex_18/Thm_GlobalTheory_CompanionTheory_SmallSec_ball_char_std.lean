-- Prove2me | Theorems.hex_eb.hex_18.Thm_GlobalTheory_CompanionTheory_SmallSec_ball_char_std
-- name    : GlobalTheory.CompanionTheory.SmallSec.ball_char_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:56.535525+00:00
-- url     : https://prove2.me/theorems/eb183683-349b-5b1d-83e8-556acdaea300
-- title:
--   Small Sec: ball char std
-- statement:
--   The Small Sec construction uses the ball char std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PFTSecFunOfNotMem.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PFTSecFunOfNotMem.lean#L20-L30

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_f6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PFTSecFunOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec

theorem GlobalTheory.CompanionTheory.SmallSec.ball_char_std {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle)
    (hψ : IsStd ψ) (m : ℕ) (a : F) :
    ∫ t, (valBall F (-(m : ℤ)) : Set F).indicator (fun _ => (1 : ℂ)) t * (ψ (t * a) : ℂ)
        ∂selfDualMeasure ψ =
      (((selfDualMeasure ψ).real (valBall F (-(m : ℤ)) : Set F) : ℝ) : ℂ) *
        (valBall F (m : ℤ) : Set F).indicator (fun _ => (1 : ℂ)) a := by sorry
