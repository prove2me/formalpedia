-- Prove2me | Theorems.hex_f1.hex_dc.Thm_OptCorrEqEFG_proposition_2
-- name    : OptCorrEqEFG.proposition_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:32.165355+00:00
-- url     : https://prove2.me/theorems/f1dc11e5-7c4c-5ca4-bd80-a9439f9028b8
-- title:
--   Proposition 2 — a QBF is true iff it has a minimal explicit proof (corrected: explicit proofs are non-empty)
-- statement:
--   Let $\Phi=Q_1x_1\cdots Q_nx_n\,\varphi$ be a quantified Boolean formula with $\varphi$ in DNF. $\Phi$ is true if and only if $\Phi$ has a minimal explicit proof $P$, an explicit proof being a non-empty set of valid pairs $(\theta,t)$ closed under flipping a universal variable after any prefix that appears in $P$, and minimality forbidding both values of an existential variable after the same prefix.
--
--   Differences from the source:
--   - correction: explicit proof: a subset P of 𝔹ⁿ × T (p. 29, no non-emptiness) → a non-empty subset P; reason: p. 12 describes a proof of Φ as "a non-empty set P of assignments"; with P = ∅ allowed every formula would have a minimal explicit proof, e.g. ∃x (x ∧ x̄) is false but ∅ satisfies both conditions vacuously
--   - encoding: variables x_1..x_n, set T of terms → variables Fin n, terms finite sets of literals indexed by Fin m; reason: Lean convention; indexing terms by position changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 2, p. 29

import Mathlib
import Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame

set_option autoImplicit false

namespace OptCorrEqEFG

/-- **Proposition 2** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 2, p. 29). A formula `Φ` is true if and only if `Φ` has
a minimal explicit proof `P`.

**Formalization Note.** `Φ = Q_1 x_1 ⋯ Q_n x_n φ` with `φ` in DNF (p. 27). An explicit proof is
non-empty, as in the Section 3 description of a proof of `Φ` (p. 12: "a non-empty set P of
assignments"); the definition on p. 29 omits it, and without it the empty set would be a minimal
explicit proof of every formula. -/
theorem proposition_2 (Φ : DNFQBF) :
    Φ.IsTrue ↔ ∃ P, Φ.IsExplicitProof P ∧ Φ.IsMinimal P := by sorry

end OptCorrEqEFG
