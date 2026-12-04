-- Prove2me | Theorems.hex_fb.hex_65.Thm_GlobalTheory_CompanionTheory_BruhatCell_inv_block_of_unitary
-- name    : GlobalTheory.CompanionTheory.BruhatCell.inv_block_of_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:58:51.888278+00:00
-- url     : https://prove2.me/theorems/fb656d6c-acb1-537a-b6fb-bd06d50500c7
-- title:
--   Bruhat Cell: inv block of unitary
-- statement:
--   The Bruhat Cell construction uses the inv block of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBruhatDecomposition.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBruhatDecomposition.lean#L16-L22

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_6f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransformStatement
import Definitions.hex_93.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SameSpanTransferMatricesStatement
import Definitions.hex_e2.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExistsStatement
import Definitions.hex_b1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.BruhatCell.inv_block_of_unitary (σ : K →+* K) {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) K}
    (h : IsUnitary σ (Jm K n) (blk4 A B C D)) :
    (blk4 A B C D)⁻¹ = blk4 (cT σ D) (-cT σ B) (-cT σ C) (cT σ A) := by sorry
