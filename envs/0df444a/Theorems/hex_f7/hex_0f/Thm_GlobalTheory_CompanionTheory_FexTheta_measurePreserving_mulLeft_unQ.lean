-- Prove2me | Theorems.hex_f7.hex_0f.Thm_GlobalTheory_CompanionTheory_FexTheta_measurePreserving_mulLeft_unQ
-- name    : GlobalTheory.CompanionTheory.FexTheta.measurePreserving_mulLeft_unQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:55.687177+00:00
-- url     : https://prove2.me/theorems/f70f312f-63a3-5005-9d2b-a38fc8a46cdc
-- title:
--   Fex Theta: measure Preserving mul Left un Q
-- statement:
--   The Fex Theta construction uses the measure Preserving mul Left un Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitTranslateValuation.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitTranslateValuation.lean#L27-L37

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta

theorem GlobalTheory.CompanionTheory.FexTheta.measurePreserving_mulLeft_unQ (v : Pl) (e : (Qv v)ˣ) (he : e ∈ unQ v) :
    MeasurePreserving (MeasurableEquiv.mulLeft e) ((multHaar (Qv v)).restrict (unQ v))
      ((multHaar (Qv v)).restrict (unQ v)) := by sorry
