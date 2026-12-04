-- Prove2me | Theorems.hex_ee.hex_ca.Thm_GlobalTheory_CompanionTheory_MoveCell_step
-- name    : GlobalTheory.CompanionTheory.MoveCell.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:37.573601+00:00
-- url     : https://prove2.me/theorems/eecaf67a-5bf8-55ad-a88a-df883aa921fe
-- title:
--   Move Cell: step
-- statement:
--   The Move Cell construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L149-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteBadScalar.lean#L149-L166

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Definitions.hex_32.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteBadScalar
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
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

theorem GlobalTheory.CompanionTheory.MoveCell.step {Ω : Type} [Field Ω] (σ : E →+* E) (ι : E →+* Ω) (c d Y : Matrix n n Ω)
    (hY : ∀ y, IsH σ y → (c - d * (Y + y.map ι)).det = 0) {h : Matrix n n E} (hh : IsH σ h) (z : Ω) :
    ∀ y, IsH σ y → (c - d * ((Y + z • h.map ι) + y.map ι)).det = 0 := by sorry
