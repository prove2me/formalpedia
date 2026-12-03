-- Prove2me | Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
-- name    : GlobalTheory.EmbChart.evFin_atPlace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:17:31.079142+00:00
-- url     : https://prove2.me/theorems/fc50d755-3c66-5d6d-8b0a-1942ec2507a4
-- title:
--   Emb Chart: ev Fin at Place
-- statement:
--   The Emb Chart construction uses the ev Fin at Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinPartIdemMulMemIff.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinPartIdemMulMemIff.lean#L32-L32

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EmbChart
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.EmbChart.evFin_atPlace (a : Fv F v) : evFin F v (atPlace v a) = a := by sorry
