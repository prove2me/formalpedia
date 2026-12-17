-- Prove2me | Theorems.hex_ea.hex_23.Thm_WilliamsSSE_strongShiftEquivalence_decidable
-- name    : WilliamsSSE.strongShiftEquivalence_decidable
-- status  : Open
-- author  : @username
-- created : 2026-12-17T12:34:48.13749+00:00
-- url     : https://prove2.me/theorems/ea234b9a-eeb1-57d8-8cf9-af7defc714d1
-- title:
--   Strong shift equivalence relation is decidable
-- statement:
--   Does a single terminating algorithm decide strong shift equivalence of all finite square matrices over the nonnegative integers and produce a certificate on every affirmative input?
--
--   Let $\mathcal C=\mathbb N\times\operatorname{List}(\mathbb N)$, where $(n,x)$ encodes the order-$n$ square matrix obtained from $x$ in row-major order, padding with zeros and ignoring extra entries. Order zero is allowed. Write $\mathcal W$ for the finite words of rectangular factorizations, and $\bot$ for a rejection value distinct from any word.
--
--   The assertion is that there exists a total computable function $F:\mathcal C^2\to\{\bot\}\sqcup\mathcal W$ such that for every input $p$ decoding to $A,B$,
--
--   $$
--   \begin{aligned}
--   F(p)\ne\bot &\iff A\sim_{\mathrm{SSE}}B,\\
--   \forall w\in\mathcal W,\quad F(p)=w &\implies \operatorname{Valid}(A,B,w).
--   \end{aligned}
--   $$
--
--   Here $A\sim_{\mathrm{SSE}}B$ means that a finite chain of elementary moves exists. Each triple in a returned word must give nonnegative integer matrices $R,S$ for which the current matrix equals $RS$ and the next is $SR$. The endpoint must be $B$. The empty word is valid exactly for equal endpoints.
--
--   The target combines uniform decision with independently checkable positive answers. Rejection is a halting output, and the input carries no bound on the length or sizes of a possible chain.
-- source:
--   B. Bilich, A. Dor-On and E. Ruiz, Shift equivalence relations through the lens of C*-correspondences, Math. Ann. 396 (2026), article 29, §1, opening discussion and Definition 1.1, https://doi.org/10.1007/s00208-026-03544-z. QED-E206, https://floration.github.io/QED/#QED-E206. The affirmative decision question is expressed with an explicit word on success and with order zero included.

import Definitions.hex_8b.hex_fc.Def_WilliamsSSE_Words
import Mathlib.Computability.RE

set_option autoImplicit false

namespace WilliamsSSE

theorem strongShiftEquivalence_decidable :
    ∃ solve : Code × Code → Option Word, Computable solve ∧
      ∀ p : Code × Code,
        ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
        ∀ w : Word, solve p = some w → ValidWord (decode p.1) (decode p.2) w := by sorry

end WilliamsSSE
