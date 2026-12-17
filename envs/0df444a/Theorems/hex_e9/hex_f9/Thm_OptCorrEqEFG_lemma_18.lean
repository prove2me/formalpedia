-- Prove2me | Theorems.hex_e9.hex_f9.Thm_OptCorrEqEFG_lemma_18
-- name    : OptCorrEqEFG.lemma_18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:36.740873+00:00
-- url     : https://prove2.me/theorems/e9f9a2f4-2d3a-5a9b-95d9-0b546a5432fc
-- title:
--   Lemma 18 — if φ is unsatisfiable, no AFCE and no AFCCE of G_φ has social welfare 1
-- statement:
--   If the CNF formula $\varphi$ is not satisfiable, then no correlation plan of $G_\varphi$ that is an AFCE has social welfare $1$, and no correlation plan that is an AFCCE has social welfare $1$.
--
--   Differences from the source:
--   - generalization: φ a 3-SAT formula → φ any CNF formula; reason: the proof uses no bound on clause size; 3-SAT is the case of at most three literals per clause
--   - reading: "no AFCE (AFCCE)" → two claims, one for AFCE and one for AFCCE; reason: the parenthesis states the same claim for AFCCE
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: players S, φ-player; actions end, c_k, literals, ⊤, ⊥ → players 0, 1; numbered actions; reason: Lean convention
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Lemma 18, p. 49

import Mathlib
import Definitions.hex_a8.hex_ea.Def_OptCorrEqEFG_SATGame
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Lemma 18** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Lemma 18, p. 49). If `φ` is not satisfiable, then there are no AFCE
(AFCCE) with social welfare `1` in `G_φ`.

**Formalization Note.** Both claims: no correlation plan that is an AFCE has social welfare `1`,
and no correlation plan that is an AFCCE has social welfare `1`. `φ` is any CNF formula. -/
theorem lemma_18 (φ : CNF) (hφ : ¬ φ.Satisfiable) :
    (∀ μ : φ.game.Prof → ℝ, φ.game.IsPlan μ → φ.game.IsAFCE μ →
        φ.game.expObj μ CNF.sw ≠ 1) ∧
    (∀ μ : φ.game.Prof → ℝ, φ.game.IsPlan μ → φ.game.IsAFCCE μ →
        φ.game.expObj μ CNF.sw ≠ 1) := by sorry

end OptCorrEqEFG
