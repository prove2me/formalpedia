-- Prove2me | Theorems.hex_ff.hex_c2.Thm_GlobalTheory_TraceClasses_isometric_iff
-- name    : GlobalTheory.TraceClasses.isometric_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:11:41.399885+00:00
-- url     : https://prove2.me/theorems/ffc2de4d-13ac-5e26-b8ce-468d29cd9b70
-- title:
--   Trace Classes: isometric iff
-- statement:
--   The Trace Classes construction uses the isometric iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L212-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean#L212-L251

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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

theorem GlobalTheory.TraceClasses.isometric_iff (G : Matrix (Fin r) (Fin r) E) (x : k ⊗[(maximalRealSubfield E)] plus P) :
    Isometric P k G x ↔ ∃ Q : Matrix (Fin r) (Fin r) (k ⊗[(maximalRealSubfield E)] E), IsUnit Q.det ∧
      gram P B k x = Qᵀ * G.map (fun e => (1 : k) ⊗ₜ[(maximalRealSubfield E)] e) * Q.map (ccBase E k) := by sorry
