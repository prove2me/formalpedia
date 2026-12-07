-- Prove2me | Theorems.hex_e8.hex_6b.Thm_GlobalTheory_CompanionTheory_SecFubini_psiC_continuous
-- name    : GlobalTheory.CompanionTheory.SecFubini.psiC_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:04.095389+00:00
-- url     : https://prove2.me/theorems/e86b1fa5-5568-50e6-8b36-35fde0aa1aaf
-- title:
--   Sec Fubini: psi C continuous
-- statement:
--   The Sec Fubini construction uses the psi C continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L19-L21

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SecFubini.psiC_continuous : Continuous psiC := by sorry
