-- Prove2me | Theorems.hex_f3.hex_35.Thm_GlobalTheory_AwayFix_Chart_compInf_smul_away
-- name    : GlobalTheory.AwayFix.Chart.compInf_smul_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:50:07.47785+00:00
-- url     : https://prove2.me/theorems/f3357356-12af-5530-9cc1-3636e36318bc
-- title:
--   Chart: comp Inf smul away
-- statement:
--   The Chart construction uses the comp Inf smul away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcCompFinAwayPtOfNotMem.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcCompFinAwayPtOfNotMem.lean#L21-L26

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinAwayIdemOfNotMem
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcCompFinAwayPtOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LFun GlobalTheory.ThK GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SWLit GlobalTheory.SWWeil GlobalTheory.SWInt GlobalTheory.LocSW
noncomputable section
open GlobalTheory GlobalTheory.AwayFix GlobalTheory.AwayFix.Chart
open GlobalTheory.AwayFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AwayFix.Chart.compInf_smul_away (w : InfinitePlace F) (a : AF F) (z : AF F ⊗[F] E) :
    compInf F E w (a • z) = evInf F w a • compInf F E w z := by sorry
