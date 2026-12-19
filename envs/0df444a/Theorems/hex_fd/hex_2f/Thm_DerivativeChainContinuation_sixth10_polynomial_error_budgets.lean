-- Prove2me | Theorems.hex_fd.hex_2f.Thm_DerivativeChainContinuation_sixth10_polynomial_error_budgets
-- name    : DerivativeChainContinuation.sixth10_polynomial_error_budgets
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:57:30.849454+00:00
-- url     : https://prove2.me/theorems/fd2f19b9-fbd0-4295-97f6-56f98abd0c5d
-- title:
--   Sixth10 polynomial error budgets
-- statement:
--   The finite sum below is indexed by $k=0,\ldots,29$ (Lean `Fin 30`). For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $i\in I_{3}$. Then
--
--   $$
--   \left(\sum_{k\in \mathsf{univ}} \left(\left(\left|\operatorname{sixth10InverseCoefficients}\!\left(i, \left(\left(\left(k+1\right)+1\right)+1\right)\right)\right| \, \left(\left(2 \, k\right) + 3\right)\right) \, \left(\frac{5}{3}\right)^{\left(k + 1\right)}\right) \le \operatorname{sixth10PolynomialDelta}\!\left(i\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.sixth10InverseCoefficients`, `DerivativeChainContinuation.sixth10PolynomialDelta` retain their exact imported definitions. Combine the earlier exact coefficient estimates and analytic inequalities on the displayed domain. The proof retains the specified coefficient tables, radii, signs, and rational constants rather than replacing them by numerical approximations.
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphNumericBudgets.lean, lines 8-32, SHA-256 b89239a8b8a08b34d39e0790a021f6c0a9c938cbec4195883776b868a91ecbfd. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_b2.hex_b9.Def_DerivativeChainContinuation_Sixth10GraphCoefficientDefs
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.sixth10_polynomial_error_budgets (i : Fin 3) :
    (∑ k : Fin 30,|sixth10InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth10PolynomialDelta i := by sorry
