-- Prove2me | Theorems.hex_e8.hex_5d.Thm_GlobalTheory_CompanionTheory_RS_ColN_blkU_neg
-- name    : GlobalTheory.CompanionTheory.RS.ColN.blkU_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:15:37.424184+00:00
-- url     : https://prove2.me/theorems/e85d8d6e-d1a0-5a05-908a-e47ce18a2b1e
-- title:
--   Col N: blk U neg
-- statement:
--   The Col N construction uses the blk U neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableInnerIBlkU.lean#L68-L71

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.CompanionTheory.RS.ColN.blkU_neg (m : ℕ) (x : UnipotentBlockColumnIndex a m m → R) : blkU (-x) = (blkU x)⁻¹ := by sorry
