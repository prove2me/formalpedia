-- Prove2me | Theorems.hex_dd.hex_87.Thm_GlobalTheory_CompanionTheory_LFSupp_sSupp
-- name    : GlobalTheory.CompanionTheory.LFSupp.sSupp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:38.127783+00:00
-- url     : https://prove2.me/theorems/dd87dd52-97d0-5800-af8a-9f71e60ee752
-- title:
--   LFSupp: s Supp
-- statement:
--   The LFSupp construction uses the s Supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L93-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionSupport.lean#L93-L113

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFSupp

theorem GlobalTheory.CompanionTheory.LFSupp.sSupp : Ad3.LFS.SSupp := by sorry
