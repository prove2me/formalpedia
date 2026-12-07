-- Prove2me | Theorems.hex_f6.hex_16.Thm_GlobalTheory_CompanionTheory_FexTheta_tu_shift_not_mem
-- name    : GlobalTheory.CompanionTheory.FexTheta.tu_shift_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:45.426674+00:00
-- url     : https://prove2.me/theorems/f616c055-147d-5958-a59b-bfa3ae85eaf1
-- title:
--   Fex Theta: tu shift not mem
-- statement:
--   The Fex Theta construction uses the tu shift not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitTranslateValuation.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitTranslateValuation.lean#L72-L76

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

theorem GlobalTheory.CompanionTheory.FexTheta.tu_shift_not_mem (Sv : Finset Pl) (e k : ∀ v : Pl, (Qv v)ˣ) (m' m : Pl →₀ ℤ)
    (hek : ∀ v, e v = k v * unifUnit (Qv v) ^ (-(m' v))) (u : ∀ v : Sv, (Qv v.1)ˣ) {v : Pl} (hv : v ∉ Sv) :
    tu Sv m u v * k v = tu Sv (m + m') (shiftEquiv Sv e u) v * e v := by sorry
