-- Prove2me | Theorems.hex_df.hex_40.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_fderiv_translate_negDiagonal
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.fderiv_translate_negDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:28.986489+00:00
-- url     : https://prove2.me/theorems/df402a91-d561-55ab-a9a6-c1280c7522a6
-- title:
--   Scratch Case2 Fourier: fderiv translate neg Diagonal
-- statement:
--   The Scratch Case2 Fourier construction uses the fderiv translate neg Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8273-L8307
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8273-L8307

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.fderiv_translate_negDiagonal (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (p : ℝ)
    (hF : DifferentiableAt ℝ
      (fun t : ℝ => F (w.1 - p + t, w.2 - p + t)) 0) :
    fderiv ℝ (fun q : ℝ => F (w.1 - q, w.2 - q)) p 1 =
      -aux_diagonalDerivative F (w.1 - p, w.2 - p) := by sorry
