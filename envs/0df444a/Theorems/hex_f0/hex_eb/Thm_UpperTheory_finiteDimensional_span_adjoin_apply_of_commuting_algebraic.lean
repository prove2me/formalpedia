-- Prove2me | Theorems.hex_f0.hex_eb.Thm_UpperTheory_finiteDimensional_span_adjoin_apply_of_commuting_algebraic
-- name    : UpperTheory.finiteDimensional_span_adjoin_apply_of_commuting_algebraic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:28.893753+00:00
-- url     : https://prove2.me/theorems/f0eb3f37-be9d-5574-b737-27a6b3f03502
-- title:
--   Upper Theory: finite Dimensional span adjoin apply of commuting algebraic
-- statement:
--   The Upper Theory construction uses the finite Dimensional span adjoin apply of commuting algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteDimensionalSpanAdjoinApplyOfCommutingAlgeb.lean#L24-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteDimensionalSpanAdjoinApplyOfCommutingAlgeb.lean#L24-L147

import Mathlib
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_79.hex_30.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalSpanAdjoinApplyOfCommutingAlgeb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ULie
open scoped TensorProduct

theorem UpperTheory.finiteDimensional_span_adjoin_apply_of_commuting_algebraic :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (s : Set (Module.End ℂ V)) (v : V), (∀ a ∈ s, ∀ b ∈ s, a * b = b * a) → FiniteDimensional ℂ (Submodule.span ℂ s) → (∀ a ∈ s, ∃ P : Polynomial ℂ, P ≠ 0 ∧ Polynomial.aeval a P v = 0) →
        FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ V => z v) '' (Algebra.adjoin ℂ s : Subalgebra ℂ (Module.End ℂ V)))) := by sorry
