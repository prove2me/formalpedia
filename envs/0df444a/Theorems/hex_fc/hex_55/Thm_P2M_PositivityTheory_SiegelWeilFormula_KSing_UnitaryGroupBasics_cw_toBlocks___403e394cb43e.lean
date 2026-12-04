-- Prove2me | Theorems.hex_fc.hex_55.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_toBlocks___403e394cb43e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_toBlocks___403e394cb43e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:32:10.680193+00:00
-- url     : https://prove2.me/theorems/fc559299-1858-56f1-bf39-a9d42ea5a365
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics cw to Blocks   403e394cb43e: P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics cw to Blocks   403e394cb43e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics cw to Blocks   403e394cb43e construction uses the P2 M Positivity Theory Siegel Weil Formula KSing Unitary Group Basics cw to Blocks   403e394cb43e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/MatrixEqFrameConjugate.lean#L218-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/MatrixEqFrameConjugate.lean#L218-L219

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
set_option linter.unusedSectionVars false
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics

theorem P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_toBlocks___403e394cb43e (d : SD σ) (w : InfinitePlace F) (X : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    d.cw w X.toBlocks₁₂ = (d.cw w X).toBlocks₁₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSing».«UnitaryGroupBasics».«cw_toBlocks₁₂» := P2M_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_toBlocks___403e394cb43e
