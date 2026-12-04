-- Prove2me | Theorems.hex_ef.hex_c5.Thm_GlobalTheory_CompanionTheory_MoveCell_vanish_all
-- name    : GlobalTheory.CompanionTheory.MoveCell.vanish_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:01:33.166982+00:00
-- url     : https://prove2.me/theorems/efc51419-cbc0-5815-a432-dd06ac21e0cc
-- title:
--   Move Cell: vanish all
-- statement:
--   The Move Cell construction uses the vanish all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L168-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L168-L230

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoveCell
open Matrix Polynomial
variable {n : Type} [Fintype n] [DecidableEq n] {E : Type} [Field E] [CharZero E]

theorem GlobalTheory.CompanionTheory.MoveCell.vanish_all {Ω : Type} [Field Ω] (σ : E →+* E) (ι : E →+* Ω) {δ : E} (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
    (c d : Matrix n n Ω) (h : ∀ y, IsH σ y → (c - d * y.map ι).det = 0) (Y : Matrix n n Ω) :
    (c - d * Y).det = 0 := by sorry
