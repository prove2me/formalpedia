-- Prove2me | Theorems.hex_df.hex_f9.Thm_P2M_GlobalTheory_T_mem_nonZeroDivisors_of_invertible_span_singleton__6333a1f9534a
-- name    : P2M_GlobalTheory_T_mem_nonZeroDivisors_of_invertible_span_singleton__6333a1f9534a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:15.681227+00:00
-- url     : https://prove2.me/theorems/dff97584-fff9-5629-83ed-c0e64c585b60
-- title:
--   P2 M Global Theory T mem non Zero Divisors of invertible span singleton  6333a1f9534a: P2 M Global Theory T mem non Zero Divisors of invertible span singleton  6333a1f9534a
-- statement:
--   The P2 M Global Theory T mem non Zero Divisors of invertible span singleton  6333a1f9534a construction uses the P2 M Global Theory T mem non Zero Divisors of invertible span singleton  6333a1f9534a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemNonZeroDivisorsOfInvertibleSpanSingletonStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemNonZeroDivisorsOfInvertibleSpanSingletonStatement.lean#L8-L9

import Mathlib
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingleton
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingletonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_nonZeroDivisors_of_invertible_span_singleton__6333a1f9534a : ∀ (A : Type) [CommRing A] (d : A), Module.Invertible A ↥(Ideal.span {d}) → d ∈ nonZeroDivisors A := by sorry

alias «GlobalTheory».«T».«mem_nonZeroDivisors_of_invertible_span_singleton'» := P2M_GlobalTheory_T_mem_nonZeroDivisors_of_invertible_span_singleton__6333a1f9534a
