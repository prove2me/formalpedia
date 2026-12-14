-- Prove2me | Theorems.hex_ed.hex_78.Thm_IntersubjGPT_proposition_S_2
-- name    : IntersubjGPT.proposition_S_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:58.245263+00:00
-- url     : https://prove2.me/theorems/ed788cfb-48e4-5480-81e0-388023b55bcb
-- title:
--   Proposition S.2 — joint measurements are (α+β−1)-intersubjective; mixing does not improve (complete) intersubjectivity
-- statement:
--   Let $S$ be a GPT system.
--
--   1. If $A\in M_S(X)$ is $\alpha$-intersubjective and $B\in M_S(Y)$ is $\beta$-intersubjective, then every joint measurement $C\in\mathrm{JM}(A,B)$ is $(\alpha+\beta-1)$-intersubjective.
--   2. Let $A,B\in M_S(X)$, $\lambda\in(0,1]$ and $C=\lambda A+(1-\lambda)B$. If $A$ is not $\alpha$-intersubjective, then $C$ is not $(1-\lambda(1-\alpha))$-intersubjective; and if $A$ is not completely $\alpha$-intersubjective, then $C$ is not completely $(1-\lambda(1-\alpha))$-intersubjective.
--
--   Adding noise never improves the degree of (complete) intersubjectivity.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source: none.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.2, p. 10

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Proposition S.2 (p. 10). (i) If `A` is α-intersubjective and `B` is β-intersubjective, every
`C ∈ JM(A, B)` is `(α + β − 1)`-intersubjective. (ii) For `C = λA + (1 − λ)B`, `λ ∈ (0, 1]`: if
`A` is not (completely) α-intersubjective, then `C` is not (completely)
`(1 − λ(1 − α))`-intersubjective. -/
theorem proposition_S_2 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X Y : Type*} [Fintype X] [Fintype Y] :
    (∀ (A : X → Sys.S → ℝ) (B : Y → Sys.S → ℝ) (α β : ℝ),
        A ∈ Meas (effects Sys.S) 1 X → B ∈ Meas (effects Sys.S) 1 Y →
        IsAlphaIntersubjective (effects Sys.S) 1 α A → IsAlphaIntersubjective (effects Sys.S) 1 β B →
        ∀ C ∈ JM (effects Sys.S) 1 A B, IsAlphaIntersubjective (effects Sys.S) 1 (α + β - 1) C) ∧
      (∀ (A B : X → Sys.S → ℝ) (t α : ℝ),
        A ∈ Meas (effects Sys.S) 1 X → B ∈ Meas (effects Sys.S) 1 X → 0 < t → t ≤ 1 →
        (¬ IsAlphaIntersubjective (effects Sys.S) 1 α A →
            ¬ IsAlphaIntersubjective (effects Sys.S) 1 (1 - t * (1 - α)) (mixture t A B)) ∧
          (¬ IsCompletelyAlphaIntersubjective (effects Sys.S) 1 α A →
            ¬ IsCompletelyAlphaIntersubjective (effects Sys.S) 1 (1 - t * (1 - α)) (mixture t A B))) := by sorry

end IntersubjGPT
