-- Prove2me | Theorems.hex_f6.hex_7f.Thm_OptCorrEqEFG_lemma_17
-- name    : OptCorrEqEFG.lemma_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:36.887889+00:00
-- url     : https://prove2.me/theorems/f67febf9-82bb-5a1b-808a-8a5159e6a8fc
-- title:
--   Lemma 17 — if φ is satisfiable, G_φ has a pure AFCE and a pure AFCCE with social welfare 1
-- statement:
--   If the CNF formula $\varphi$ is satisfiable, then $G_\varphi$ has a pure AFCE with expected social welfare $1$, and $G_\varphi$ has a pure AFCCE with expected social welfare $1$.
--
--   Differences from the source:
--   - generalization: φ a 3-SAT formula → φ any CNF formula (clauses finite sets of literals); reason: the statement and the paper's proof use no bound on clause size; a 3-SAT formula is the case of at most three literals per clause
--   - reading: "a pure AFCE (AFCCE)" → two claims: a pure AFCE with welfare 1 and a pure AFCCE with welfare 1; reason: the parenthesis states the same claim for AFCCE
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: players S, φ-player; actions end, c_k, literals, ⊤, ⊥ → players 0, 1; numbered actions; reason: Lean convention
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Lemma 17, p. 49

import Mathlib
import Definitions.hex_a8.hex_ea.Def_OptCorrEqEFG_SATGame
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Lemma 17** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Lemma 17, p. 49). If `φ` is satisfiable, there is a pure AFCE (AFCCE)
with expected social value `1` in `G_φ`.

**Formalization Note.** Both readings of "(AFCCE)": a pure AFCE with social welfare `1` exists,
and a pure AFCCE with social welfare `1` exists. A pure equilibrium is the Dirac plan of a pure
profile. `φ` is any CNF formula (3-SAT formulas are those with at most three literals per
clause). -/
theorem lemma_17 (φ : CNF) (hφ : φ.Satisfiable) :
    (∃ σ : φ.game.Prof, φ.game.IsAFCE (φ.game.dirac σ) ∧
        φ.game.expObj (φ.game.dirac σ) CNF.sw = 1) ∧
    (∃ σ : φ.game.Prof, φ.game.IsAFCCE (φ.game.dirac σ) ∧
        φ.game.expObj (φ.game.dirac σ) CNF.sw = 1) := by sorry

end OptCorrEqEFG
