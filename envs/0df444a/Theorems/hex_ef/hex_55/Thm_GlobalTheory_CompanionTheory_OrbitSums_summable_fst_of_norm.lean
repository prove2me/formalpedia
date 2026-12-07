-- Prove2me | Theorems.hex_ef.hex_55.Thm_GlobalTheory_CompanionTheory_OrbitSums_summable_fst_of_norm
-- name    : GlobalTheory.CompanionTheory.OrbitSums.summable_fst_of_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:55.932159+00:00
-- url     : https://prove2.me/theorems/ef55a628-8899-5914-9886-e81824ed540c
-- title:
--   Orbit Sums: summable fst of norm
-- statement:
--   The Orbit Sums construction uses the summable fst of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumOverCosetRepresentatives.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSumOverCosetRepresentatives.lean#L14-L18

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_b7.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSumOverCosetRepresentatives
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitSums

theorem GlobalTheory.CompanionTheory.OrbitSums.summable_fst_of_norm {Q K : Type} [Finite K] (G : Q → ℂ)
    (hn : Summable (fun q => ‖G q‖)) : Summable (fun p : Q × K => G p.1) := by sorry
