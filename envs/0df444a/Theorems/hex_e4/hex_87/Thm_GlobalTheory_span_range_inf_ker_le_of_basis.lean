-- Prove2me | Theorems.hex_e4.hex_87.Thm_GlobalTheory_span_range_inf_ker_le_of_basis
-- name    : GlobalTheory.span_range_inf_ker_le_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:38:43.69868+00:00
-- url     : https://prove2.me/theorems/e4874b2a-11b5-5913-8fdd-1646c705bdbd
-- title:
--   Global Theory: span range inf ker le of basis
-- statement:
--   The Global Theory construction uses the span range inf ker le of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeInfKerLeOfBasis.lean#L32-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeInfKerLeOfBasis.lean#L32-L59

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_39.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeInfKerEqSpanRationalKer
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeInfKerLeOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory

theorem GlobalTheory.span_range_inf_ker_le_of_basis {K : Type} [Field K] (σ : K →+* ℂ) {W E A I : Type}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E] [AddCommGroup A] [Module K A]
    [Finite I] {n : ℕ} (b : Module.Basis I K A)
    (j : (Fin n → K) →ₛₗ[σ] W) (j' : A →ₛₗ[σ] E) (f : W →ₗ[ℂ] E) (g : (Fin n → K) →ₗ[K] A)
    (hli : LinearIndependent ℂ (fun i => j' (b i))) (hf : ∀ x, f (j x) = j' (g x)) :
    Submodule.span ℂ (Set.range j) ⊓ LinearMap.ker f = Submodule.span ℂ (j '' {x | g x = 0}) := by sorry
