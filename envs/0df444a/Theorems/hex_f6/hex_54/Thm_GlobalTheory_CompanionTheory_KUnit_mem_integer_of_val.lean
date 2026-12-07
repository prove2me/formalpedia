-- Prove2me | Theorems.hex_f6.hex_54.Thm_GlobalTheory_CompanionTheory_KUnit_mem_integer_of_val
-- name    : GlobalTheory.CompanionTheory.KUnit.mem_integer_of_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:53.459607+00:00
-- url     : https://prove2.me/theorems/f654789c-21a5-5218-b1ad-ad2a7a0c3803
-- title:
--   KUnit: mem integer of val
-- statement:
--   The KUnit construction uses the mem integer of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalUnitIntegralAlmostEverywhere.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalUnitIntegralAlmostEverywhere.lean#L30-L37

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitIntegralAlmostEverywhere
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUnit

theorem GlobalTheory.CompanionTheory.KUnit.mem_integer_of_val (K : Type) [Field K] [NumberField K] (w : PlK K) {k : K}
    (h : ¬ 1 < w.valuation K k) : algebraMap K (Kv K w) k ∈ 𝒪[Kv K w] := by sorry
