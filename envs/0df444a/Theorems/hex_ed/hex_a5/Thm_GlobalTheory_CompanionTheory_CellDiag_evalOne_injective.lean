-- Prove2me | Theorems.hex_ed.hex_a5.Thm_GlobalTheory_CompanionTheory_CellDiag_evalOne_injective
-- name    : GlobalTheory.CompanionTheory.CellDiag.evalOne_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:21.075741+00:00
-- url     : https://prove2.me/theorems/eda54cd5-301f-5cc2-bf52-fe22f202ae11
-- title:
--   Cell Diag: eval One injective
-- statement:
--   The Cell Diag construction uses the eval One injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorScalarDiagonal.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorScalarDiagonal.lean#L17-L38

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_3b.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorScalarDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellDiag

theorem GlobalTheory.CompanionTheory.CellDiag.evalOne_injective {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (H : Subgroup G) (hH : H = ⊤) (σ : Representation ℂ H W) :
    Function.Injective (evalOne H σ) := by sorry
