-- Prove2me | Theorems.hex_e8.hex_d0.Thm_P2M_PositivityTheory_SiegelWeilFormula_KWhit_incM_mul__a6116cb5d0a7
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KWhit_incM_mul__a6116cb5d0a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:24:00.942298+00:00
-- url     : https://prove2.me/theorems/e8d03c29-70aa-5f45-813d-e868b7ff1597
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KWhit inc M mul  a6116cb5d0a7: P2 M Positivity Theory Siegel Weil Formula KWhit inc M mul  a6116cb5d0a7
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KWhit inc M mul  a6116cb5d0a7 construction uses the P2 M Positivity Theory Siegel Weil Formula KWhit inc M mul  a6116cb5d0a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L132-L133

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_d6.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ParabolicLowerBlockZero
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
local notation:70 X:70 " ⬝ " Y:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid X Y
omit [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_KWhit_incM_mul__a6116cb5d0a7 {a b c : Type} [Fintype b] (X : Matrix a b E) (Y : Matrix b c E) :
    incM F (X ⬝ Y) = incM F X ⬝ incM F Y := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KWhit».«incM_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KWhit_incM_mul__a6116cb5d0a7
