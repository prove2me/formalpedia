-- Prove2me | Theorems.hex_e0.hex_ba.Thm_GlobalTheory_T_trace_dual_uniform_denominator
-- name    : GlobalTheory.T.trace_dual_uniform_denominator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:51:46.134241+00:00
-- url     : https://prove2.me/theorems/e0ba5fce-63bd-5f93-9b3a-3388bbb7b968
-- title:
--   T: trace dual uniform denominator
-- statement:
--   The T construction uses the trace dual uniform denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceDualUniformDenominatorStatement.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceDualUniformDenominatorStatement.lean#L18-L21

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominator
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominatorStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_dual_uniform_denominator : ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* E) {n : ℕ} (A : Matrix (Fin n) (Fin n) E), A.det ≠ 0 →
    ∃ (m : ℕ) (β : Fin m → Fin n → 𝓞 E) (D : ℕ), D ≠ 0 ∧ ∀ ξ : Fin n → E,
      (∀ j, ∃ z : ℤ, Algebra.trace ℚ E (ξ ⬝ᵥ A *ᵥ fun i => σ (β j i)) = z) → ∀ i, ∃ o : 𝓞 E, (D : E) * ξ i = o := by sorry
