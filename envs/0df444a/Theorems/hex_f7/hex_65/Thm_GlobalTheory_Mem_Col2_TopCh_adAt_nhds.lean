-- Prove2me | Theorems.hex_f7.hex_65.Thm_GlobalTheory_Mem_Col2_TopCh_adAt_nhds
-- name    : GlobalTheory.Mem.Col2.TopCh.adAt_nhds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:04:49.182785+00:00
-- url     : https://prove2.me/theorems/f7650f71-8941-5c28-a53c-48080e6f7c61
-- title:
--   Top Ch: ad At nhds
-- statement:
--   The Top Ch construction uses the ad At nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QbKLeLocLev.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QbKLeLocLev.lean#L19-L42

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QbKLeLocLev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct Topology
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
attribute [local instance] rlt_top rlt_topRing
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TopCh
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Mem.Col2.TopCh.adAt_nhds (P : HeightOneSpectrum (𝓞 E)) {c : E} (hc : c ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : AfE F E), ∃ z ∈ P.adicCompletionIntegers E, adAt F P y = algebraMap E (P.adicCompletion E) c * z := by sorry
