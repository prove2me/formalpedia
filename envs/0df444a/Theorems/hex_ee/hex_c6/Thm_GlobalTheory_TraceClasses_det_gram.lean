-- Prove2me | Theorems.hex_ee.hex_c6.Thm_GlobalTheory_TraceClasses_det_gram
-- name    : GlobalTheory.TraceClasses.det_gram
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:42.458784+00:00
-- url     : https://prove2.me/theorems/eec6a2ef-b87c-5590-aaf6-0558f4a9a376
-- title:
--   Trace Classes: det gram
-- statement:
--   The Trace Classes construction uses the det gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L262-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L262-L277

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
variable {B} {b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)} (hB : ∀ i, B i = b i)
include hB

theorem GlobalTheory.TraceClasses.det_gram (x : k ⊗[(maximalRealSubfield E)] plus P) :
    (gram P B k x).det = algebraMap k _ (Algebra.norm k x) * (1 : k) ⊗ₜ[(maximalRealSubfield E)] (gramRat P B 1).det := by sorry
