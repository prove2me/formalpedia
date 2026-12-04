-- Prove2me | Theorems.hex_ea.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_Ldexa_Bf_incM
-- name    : PositivityTheory.SiegelWeilFormula.Ldexa.Bf_incM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:07:02.630484+00:00
-- url     : https://prove2.me/theorems/eaea3062-460d-5a9c-bb04-4f82de53b702
-- title:
--   Ldexa: Bf inc M
-- statement:
--   The Ldexa construction uses the Bf inc M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/BilinearFormExamples/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L78-L84

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_24.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_AdelicCoordinatesEvalZeroFormMemAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexa
open PositivityTheory.SiegelWeilFormula.Ald
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option linter.unusedSectionVars false

theorem PositivityTheory.SiegelWeilFormula.Ldexa.Bf_incM [FiniteDimensional F E] {m n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin m) (Fin m) E) (X Z : Matrix (Fin m) (Fin n) E) :
    Bf σ J (incM F X) (incM F Z) = algebraMap F (AF F) (Algebra.trace F E (Xᵀ * J * Z.map σ).trace) := by sorry
