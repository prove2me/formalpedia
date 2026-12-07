-- Prove2me | Theorems.hex_ff.hex_6f.Thm_GlobalTheory_T_whittaker_well_defined
-- name    : GlobalTheory.T.whittaker_well_defined
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:39.809594+00:00
-- url     : https://prove2.me/theorems/ff6ff396-1b00-5074-a4c9-fa6e959b16fb
-- title:
--   T: whittaker well defined
-- statement:
--   The T construction uses the whittaker well defined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefinedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefinedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_bf.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefinedStatement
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

theorem GlobalTheory.T.whittaker_well_defined : Ad3.SchwartzSpaceL2.SWd := by sorry
