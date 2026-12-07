-- Prove2me | Theorems.hex_e4.hex_bf.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__b28351bfcfe2
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__b28351bfcfe2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:56:49.710772+00:00
-- url     : https://prove2.me/theorems/e4bfc888-3f7f-53f6-a847-1bcc9af143a9
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  b28351bfcfe2: P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  b28351bfcfe2
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  b28351bfcfe2 construction uses the P2 M Positivity Theory Siegel Weil Formula Ald emb Q to Cols  b28351bfcfe2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartA.lean#L46-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ChartA.lean#L46-L61

import Definitions.hex_63.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartFacts
import Definitions.hex_7d.hex_98.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_UnitaryConjIff
import Definitions.hex_ad.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__b28351bfcfe2 {m n N : ℕ} (h : n + 1 = N) (Q : Matrix (Fin m) (Fin n ⊕ Fin n) (AE F E)) :
    (embQ h Q).toCols₁ = ext0 h Q.toCols₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«embQ_toCols₁» := P2M_PositivityTheory_SiegelWeilFormula_Ald_embQ_toCols__b28351bfcfe2
