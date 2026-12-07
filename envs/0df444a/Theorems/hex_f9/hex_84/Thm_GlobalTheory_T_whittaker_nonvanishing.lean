-- Prove2me | Theorems.hex_f9.hex_84.Thm_GlobalTheory_T_whittaker_nonvanishing
-- name    : GlobalTheory.T.whittaker_nonvanishing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:55.450195+00:00
-- url     : https://prove2.me/theorems/f984f94e-713c-580c-80e4-45ec7cf1b2d4
-- title:
--   T: whittaker nonvanishing
-- statement:
--   The T construction uses the whittaker nonvanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_c6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.whittaker_nonvanishing : Ad3.SchwartzSpaceL2.SNe := by sorry
