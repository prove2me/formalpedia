-- Prove2me | Theorems.hex_f8.hex_85.Thm_GlobalTheory_T_pm_exactness_of_exP
-- name    : GlobalTheory.T.pm_exactness_of_exP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:57:04.40414+00:00
-- url     : https://prove2.me/theorems/f885ade5-303c-539d-a21b-5e27c0584cfc
-- title:
--   T: pm exactness of ex P
-- statement:
--   The T construction uses the pm exactness of ex P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PmExactnessOfExPStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PmExactnessOfExPStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExP
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_ec.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pm_exactness_of_exP : ∀ {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (P : PM.{0} R ι), ExP P.M (fun h x => P.res h x) → P.Ex := by sorry
