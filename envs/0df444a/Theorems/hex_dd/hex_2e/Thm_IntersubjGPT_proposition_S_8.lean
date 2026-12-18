-- Prove2me | Theorems.hex_dd.hex_2e.Thm_IntersubjGPT_proposition_S_8
-- name    : IntersubjGPT.proposition_S_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:05.137627+00:00
-- url     : https://prove2.me/theorems/dd2ec5f2-2891-5703-af50-d14ba0301338
-- title:
--   Proposition S.8 — a joint measurement of intersubjective EVMs is intersubjective
-- statement:
--   Let $S$ be a GPT system and $A\in M_S(X)$, $B\in M_S(Y)$ intersubjective EVMs (Definition S.1). Then every joint measurement $C\in\mathrm{JM}(A,B)$ is intersubjective.
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
--
--   Differences from the source:
--   - encoding: an EVM is defined on the σ-algebra Σ_X → a map on all subsets of X, equal to 0 on non-measurable sets; reason: a convention that changes no EVM on Σ_X; it makes equality of EVMs mean equality on Σ_X
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.8, p. 15

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

namespace IntersubjGPT

/-- Proposition S.8 (p. 15). If two EVMs `A` and `B` are intersubjective (Definition S.1), every
joint measurement `C ∈ JM(A, B)` is intersubjective. -/
theorem proposition_S_8 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (A : Set X → Sys.S → ℝ)
    (B : Set Y → Sys.S → ℝ) (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) (hB : B ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) Y)
    (hAI : IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) A) (hBI : IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) B) :
    ∀ C ∈ JMevm (effects Sys.S) 1 (gptEval Sys.S) A B, IsIntersubjectiveEVM (effects Sys.S) 1 (gptEval Sys.S) C := by sorry

end IntersubjGPT
