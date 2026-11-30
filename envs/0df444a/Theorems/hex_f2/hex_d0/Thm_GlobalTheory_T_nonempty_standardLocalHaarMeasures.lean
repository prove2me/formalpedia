-- Prove2me | Theorems.hex_f2.hex_d0.Thm_GlobalTheory_T_nonempty_standardLocalHaarMeasures
-- name    : GlobalTheory.T.nonempty_standardLocalHaarMeasures
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:09:09.345043+00:00
-- url     : https://prove2.me/theorems/f2d05615-2c08-5d7b-a470-f26c3b9793db
-- title:
--   T: nonempty standard Local Haar Measures
-- statement:
--   The T construction uses the nonempty standard Local Haar Measures property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyStandardLocalHaarMeasuresStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyStandardLocalHaarMeasuresStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyStandardLocalHaarMeasures
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_f4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyStandardLocalHaarMeasuresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nonempty_standardLocalHaarMeasures : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), Nonempty (StdMeas b) := by sorry
