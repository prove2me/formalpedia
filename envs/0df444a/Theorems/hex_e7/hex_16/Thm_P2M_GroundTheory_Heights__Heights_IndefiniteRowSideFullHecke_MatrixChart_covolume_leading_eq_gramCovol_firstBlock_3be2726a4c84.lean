-- Prove2me | Theorems.hex_e7.hex_16.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_leading_eq_gramCovol_firstBlock_3be2726a4c84
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_leading_eq_gramCovol_firstBlock_3be2726a4c84
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:47.905775+00:00
-- url     : https://prove2.me/theorems/e716b8c3-5a6a-5b83-9e4f-4bc012e2650b
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart covolume leading eq gram Covol first Block 3be2726a4c84: P2 M Ground Theory Heights  Heights Indefinite Row Side Full He
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart covolume leading eq gram Covol first Block 3be2726a4c84 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart covolume leading eq gram Covol first Block 3be2726a4c84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L422-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L422-L426

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_leading_eq_gramCovol_firstBlock_3be2726a4c84 {g r : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ)
    (hr : r ≤ g) :
    GroundTheory.Heights₂.Heights.covolume Y (fun j : Fin r => Pi.single (Fin.castLE hr j) (1 : ℂ)) =
      gramCovol Y (firstBlock hr) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«covolume_leading_eq_gramCovol_firstBlock» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_leading_eq_gramCovol_firstBlock_3be2726a4c84
