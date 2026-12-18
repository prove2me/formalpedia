-- Prove2me | Theorems.hex_e8.hex_d4.Thm_IntersubjGPT_lemma_S_10
-- name    : IntersubjGPT.lemma_S_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:07.858904+00:00
-- url     : https://prove2.me/theorems/e8d4c3de-bb3a-57e2-88c2-b6c93e6b86b3
-- title:
--   Lemma S.10 — extreme EVMs ⇔ unique joint measurements ⇔ unique joint measurement with a nontrivial coin
-- statement:
--   Let $S$ be a GPT system and $A\in M_S(X)$ an EVM. The following are equivalent:
--
--   1. $A$ is an extreme point of $M_S(X)$;
--   2. for every EVM $B$, if a joint measurement of $A$ and $B$ exists, it is unique;
--   3. there is a nontrivial coin-tossing measurement $B(V)=\mu(V)1_S$ ($\mu$ a probability measure with $0<\mu(V)<1$ for some measurable $V$) such that the joint measurement of $A$ and $B$ is unique.
--
--   **Formalization Note** An EVM is a map from subsets of $X$ to effects that is an effect on every measurable set, equals $1_S$ on $X$, is $\sigma$-additive at every state, and is $0$ on non-measurable sets; this last convention only makes equality of EVMs (uniqueness of joint measurements, extreme points) refer to $\Sigma_X$.
--
--   Differences from the source:
--   - encoding: the three conditions are equivalent → (i) ↔ (ii) and (i) ↔ (iii); reason: the same equivalence
--   - encoding: 'if a joint measurement exists, it is unique' / 'the joint measurement is unique' → JM(A, B) is a subsingleton; reason: existence is the hypothesis in (ii) and automatic in (iii) (the product A(U)μ(V))
--   - encoding: an EVM is defined on the σ-algebra Σ_X → a map on all subsets of X, equal to 0 on non-measurable sets; reason: a convention that changes no EVM on Σ_X; it makes equality of EVMs mean equality on Σ_X
--   - encoding: every measurable space Y (coarse-grainings, measurements B) → measurable spaces Y in the same universe as X; reason: a Lean universe convention; every measurable space of the paper's examples, and the two-outcome spaces used in the proofs, are included
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Lemma S.10, p. 16

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

universe u

namespace IntersubjGPT

/-- Lemma S.10 (p. 16). For an EVM `A ∈ M_S(X)` the following are equivalent: (i) `A` is an
extreme point of `M_S(X)`; (ii) for every EVM `B`, a joint measurement of `A` and `B`, if it
exists, is unique; (iii) there is a nontrivial coin-tossing EVM `B = μ(·) 1_S` such that the
joint measurement of `A` and `B` is unique. -/
theorem lemma_S_10 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type u} [MeasurableSpace X] (A : Set X → Sys.S → ℝ)
    (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) :
    (A ∈ Set.extremePoints ℝ (EVMs (effects Sys.S) 1 (gptEval Sys.S) X) ↔
        ∀ (Y : Type u) [MeasurableSpace Y] (B : Set Y → Sys.S → ℝ), B ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) Y →
          (JMevm (effects Sys.S) 1 (gptEval Sys.S) A B).Subsingleton) ∧
      (A ∈ Set.extremePoints ℝ (EVMs (effects Sys.S) 1 (gptEval Sys.S) X) ↔
        ∃ (Y : Type u) (_ : MeasurableSpace Y) (μ : MeasureTheory.Measure Y),
          MeasureTheory.IsProbabilityMeasure μ ∧
          (∃ W, MeasurableSet W ∧ 0 < μ W ∧ μ W < 1) ∧
          (JMevm (effects Sys.S) 1 (gptEval Sys.S) A (coinEVM (1 : Sys.S → ℝ) μ)).Subsingleton) := by sorry

end IntersubjGPT
