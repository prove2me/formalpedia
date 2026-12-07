-- Prove2me | Theorems.hex_f3.hex_03.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CompactTest_exists_compactSupport_ne_zero_5aa557c16fd8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__CompactTest_exists_compactSupport_ne_zero_5aa557c16fd8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:52.170632+00:00
-- url     : https://prove2.me/theorems/f303cd32-9bb6-5529-9584-ac6d876f59f1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Compact Test exists compact Support ne zero 5aa557c16fd8: P2 M Global Theory Companion Theory Hypotheses  Compact Test exists compact Support ne zero 5a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Compact Test exists compact Support ne zero 5aa557c16fd8 construction uses the P2 M Global Theory Companion Theory Hypotheses  Compact Test exists compact Support ne zero 5aa557c16fd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSchwartzBruhatCompactSupportNonzero.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSchwartzBruhatCompactSupportNonzero.lean#L19-L30

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_71.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TraceGramDetNeZero
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_b1.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesAction
import Definitions.hex_dc.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TupOfCv
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Definitions.hex_bd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSchwartzBruhatCompactSupportNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.CompactTest
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta
open scoped TensorProduct ENNReal Matrix NumberField.AdeleRing

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__CompactTest_exists_compactSupport_ne_zero_5aa557c16fd8 :
    ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] [DecidableEq ι],
      ∃ f ∈ schwartzBruhatPi F ι, HasCompactSupport f ∧ f 0 ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«CompactTest».«exists_compactSupport_ne_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__CompactTest_exists_compactSupport_ne_zero_5aa557c16fd8
