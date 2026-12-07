-- Prove2me | Theorems.hex_f7.hex_3d.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_BndFin_measurable_nrm
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.measurable_nrm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:36.467228+00:00
-- url     : https://prove2.me/theorems/f73d7c14-b6d6-5652-b491-9bb50f09ab1c
-- title:
--   Bnd Fin: measurable nrm
-- statement:
--   The Bnd Fin construction uses the measurable nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean#L40-L41

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.measurable_nrm : Measurable fun g : M22 => nrm (Matrix.of g) := by sorry
