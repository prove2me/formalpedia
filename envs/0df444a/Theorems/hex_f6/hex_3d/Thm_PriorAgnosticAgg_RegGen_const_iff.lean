-- Prove2me | Theorems.hex_f6.hex_3d.Thm_PriorAgnosticAgg_RegGen_const_iff
-- name    : PriorAgnosticAgg.RegGen_const_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:38:30.507527+00:00
-- url     : https://prove2.me/theorems/f63d4cf5-b235-5620-a04a-2f93a85beb36
-- title:
--   General-minimax aggregators output $1/2$ at $(\tfrac12,\tfrac12)$; $f\equiv c$ is minimax iff $c=\tfrac12$
-- statement:
--   **The constant $\tfrac12$ is the only constant minimax aggregator on general structures, and every minimax aggregator outputs $\tfrac12$ at $(\tfrac12,\tfrac12)$.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregator $f$ over all binary-state information structures (Section 4.2), whose minimax value is $\tfrac14$ (Corollary 4.2).
--
--   1. For every $f:\mathbb R^2\to\mathbb R$ with $R_{\mathrm{Gen}}(f)\le\tfrac14$,
--   $$f\bigl(\tfrac12,\tfrac12\bigr)=\tfrac12 .$$
--   2. For every real constant $c$,
--   $$R_{\mathrm{Gen}}(f\equiv c)=\tfrac14\iff c=\tfrac12 .$$
--
--   Corollary 4.2 exhibits the constant rule $f\equiv\tfrac12$ as a minimax aggregator; part 2 shows it is the unique constant one, and part 1 pins down the value of every minimax aggregator when both experts report $\tfrac12$.
--
--   **Formalization Note** `RegGen f` is `EReal`-valued; the constant aggregator is `fun _ _ => c`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19): minimax value 1/4 achieved by the constant rule 1/2

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_const_iff :
    (∀ f : ℝ → ℝ → ℝ, RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal) → f (1 / 2) (1 / 2) = 1 / 2) ∧
      ∀ c : ℝ, RegGen.{u} (fun _ _ => c) = ((1 / 4 : ℝ) : EReal) ↔ c = 1 / 2 := by sorry
end PriorAgnosticAgg
