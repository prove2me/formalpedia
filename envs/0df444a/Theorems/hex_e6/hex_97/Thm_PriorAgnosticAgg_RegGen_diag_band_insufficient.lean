-- Prove2me | Theorems.hex_e6.hex_97.Thm_PriorAgnosticAgg_RegGen_diag_band_insufficient
-- name    : PriorAgnosticAgg.RegGen_diag_band_insufficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:26:11.859941+00:00
-- url     : https://prove2.me/theorems/e697d4be-1fa7-5f20-a826-90844fe4e4ba
-- title:
--   The diagonal band does not imply minimax regret
-- statement:
--   **The diagonal band is necessary but not sufficient for minimaxity.** Every aggregator $f$ with $R_{\mathrm{Gen}}(f)\le\tfrac14$ satisfies the diagonal band
--   $$\min\bigl(\tfrac12,\,2x-\tfrac12\bigr)\ \le\ f(x,x)\ \le\ \max\bigl(\tfrac12,\,2x-\tfrac12\bigr)\qquad(0<x<1),$$
--   that is, $|f(x,x)-x|\le|x-\tfrac12|$. Here $R_{\mathrm{Gen}}$ is the worst-case expected squared regret over binary-state information structures (Section 4.2), whose minimax value is $\tfrac14$ (Corollary 4.2).
--
--   The converse fails. There is an aggregator $f$ with the following properties:
--
--   1. $f$ is jointly continuous;
--   2. $f$ maps $[0,1]^2$ into $[0,1]$;
--   3. $f$ satisfies the diagonal band for **every** real $x$;
--   4. $R_{01}(f)\ge\tfrac{21}{80}$ and $R_{\mathrm{Gen}}(f)\ge\tfrac{21}{80}>\tfrac14$, where $R_{01}$ is the worst case over the two-expert structures of Section 3.
--
--   An explicit example is the tent profile of the average,
--   $$f(x_1,x_2)=A+s(A-\tfrac12),\qquad A=\tfrac{x_1+x_2}2,\qquad s(Y)=\max\bigl(0,\min(Y,\tfrac14-Y)\bigr)+\min\bigl(0,\max(Y,-\tfrac14-Y)\bigr).$$
--   It agrees with the steepest band-compatible profile $\tfrac12+2(A-\tfrac12)$ for $|A-\tfrac12|\le\tfrac18$ and returns to the simple average for $|A-\tfrac12|\ge\tfrac14$. Minimaxity therefore depends on off-diagonal behaviour that the diagonal test does not see.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; Section 3 (two-expert model with binary state)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_diag_band_insufficient :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, f x y ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x : ℝ, min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2)) ∧
      ((21 / 80 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      ((21 / 80 : ℝ) : EReal) ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
