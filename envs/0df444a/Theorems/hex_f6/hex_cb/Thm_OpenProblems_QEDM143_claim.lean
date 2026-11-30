-- Prove2me | Theorems.hex_f6.hex_cb.Thm_OpenProblems_QEDM143_claim
-- name    : OpenProblems.QEDM143.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:58.35328+00:00
-- url     : https://prove2.me/theorems/f6cb5d7c-7cd9-43bb-9097-e64f29e3bca0
-- title:
--   Hats on a flat torus: how much must be left uncovered?
-- statement:
--   Let $H$ be the hat polykite (area normalised to $1$); copies may be rotated and reflected. For a lattice $\Lambda\subset\mathbb R^2$ of covolume $A$, a packing of $T_\Lambda=\mathbb R^2/\Lambda$ is a finite family of isometric copies of $H$ in $T_\Lambda$ with disjoint interiors (each copy embedded). Let $g(A)=\inf_{\Lambda:\,\mathrm{covol}(\Lambda)=A}\ \inf_{\text{packings}}\ \big(A-\#\text{copies}\big)$. Trivially $g(A)=O(\sqrt A)$. (i) Prove $g(A)\to\infty$ as $A\to\infty$. (ii) Determine the order of growth of $g$; in particular, is $g(A)\asymp\sqrt A$? Board target (the Lean Claim): (i); the infimum ranges over all lattices of covolume $A$, including arbitrarily thin tori. (ii) is a further question.
-- source:
--   QED open problem QED-M143, https://floration.github.io/QED/#QED-M143

import Mathlib
import Definitions.hex_61.hex_82.Def_QED_M143

namespace OpenProblems.QEDM143
theorem claim : Claim := by sorry
end OpenProblems.QEDM143
