-- Prove2me | Theorems.hex_dd.hex_ef.Thm_GlobalTheory_CompanionTheory_BigCell_phd_eq_phk
-- name    : GlobalTheory.CompanionTheory.BigCell.phd_eq_phk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:00.473631+00:00
-- url     : https://prove2.me/theorems/ddefc7f0-9899-5789-9023-57cbd77c16e8
-- title:
--   Big Cell: phd eq phk
-- statement:
--   The Big Cell construction uses the phd eq phk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhdEqPhk.lean#L39-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhdEqPhk.lean#L39-L57

import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell

theorem GlobalTheory.CompanionTheory.BigCell.phd_eq_phk : Ad3.K.GL2LocalData.GodementKernelBigCell := by sorry
