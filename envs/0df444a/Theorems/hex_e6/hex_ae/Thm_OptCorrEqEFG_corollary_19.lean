-- Prove2me | Theorems.hex_e6.hex_ae.Thm_OptCorrEqEFG_corollary_19
-- name    : OptCorrEqEFG.corollary_19
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:45.505399+00:00
-- url     : https://prove2.me/theorems/e6ae7f2c-d2f4-5610-aaa3-fc0285c3da0a
-- title:
--   Corollary 19 — G_φ has a pure AFCE (resp. AFCCE) iff φ is satisfiable
-- statement:
--   For every CNF formula $\varphi$: $G_\varphi$ has a pure AFCE if and only if $\varphi$ is satisfiable, and $G_\varphi$ has a pure AFCCE if and only if $\varphi$ is satisfiable.
--
--   Differences from the source:
--   - generalization: φ a 3-SAT formula → φ any CNF formula; reason: the proof uses no bound on clause size; 3-SAT is the case of at most three literals per clause
--   - reading: "a pure AFCE (AFCCE)" → two equivalences, one for AFCE and one for AFCCE; reason: the parenthesis states the same claim for AFCCE
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: players S, φ-player; actions end, c_k, literals, ⊤, ⊥ → players 0, 1; numbered actions; reason: Lean convention
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Corollary 19, p. 49

import Mathlib
import Definitions.hex_a8.hex_ea.Def_OptCorrEqEFG_SATGame
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Corollary 19** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Corollary 19, p. 49). `G_φ` has a pure AFCE (AFCCE) if and only if
`φ` is satisfiable.

**Formalization Note.** Both claims, as a conjunction: `G_φ` has a pure AFCE iff `φ` is
satisfiable, and `G_φ` has a pure AFCCE iff `φ` is satisfiable. `φ` is any CNF formula. -/
theorem corollary_19 (φ : CNF) :
    ((∃ σ : φ.game.Prof, φ.game.IsAFCE (φ.game.dirac σ)) ↔ φ.Satisfiable) ∧
    ((∃ σ : φ.game.Prof, φ.game.IsAFCCE (φ.game.dirac σ)) ↔ φ.Satisfiable) := by sorry

end OptCorrEqEFG
