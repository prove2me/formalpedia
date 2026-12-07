-- Prove2me | Theorems.hex_e7.hex_8b.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__97ac1d40cdbb
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__97ac1d40cdbb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:37.972662+00:00
-- url     : https://prove2.me/theorems/e78b0819-5c55-5ffa-8dc5-4ddbd4ad4c09
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  97ac1d40cdbb: P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  97ac1d40cdbb
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  97ac1d40cdbb construction uses the P2 M Positivity Theory Siegel Weil Formula kunf to Blocks   mul  97ac1d40cdbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/MemStabiliserIffFrameLowerBlock.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/MemStabiliserIffFrameLowerBlock.lean#L17-L20

import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_54.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_CellsSub
import Definitions.hex_08.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MemStabiliserIffFrameLowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} {nb : nA σ Y b → G2 σ Y}

theorem P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__97ac1d40cdbb {R : Type} [CommRing R] (X Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    (X * Z).toBlocks₁₁ = X.toBlocks₁₁ * Z.toBlocks₁₁ + X.toBlocks₁₂ * Z.toBlocks₂₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kunf».«toBlocks₁₁_mul'» := P2M_PositivityTheory_SiegelWeilFormula_kunf_toBlocks___mul__97ac1d40cdbb
