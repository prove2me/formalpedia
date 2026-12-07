-- Prove2me | Theorems.hex_f6.hex_75.Thm_IncompatRoI_coefficient_two_optimal
-- name    : IncompatRoI.coefficient_two_optimal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:57.338432+00:00
-- url     : https://prove2.me/theorems/f6755eb5-d468-57aa-9a43-e3464278aa5e
-- title:
--   Section 4.1 — $E/(2R)\to1$ as $d\to\infty$; the coefficient 2 cannot be improved
-- statement:
--   Fix $n\ge2$ and consider the $n$ identity channels on $\mathbb C^d$. Then
--   $$\lim_{d\to\infty}\frac{E(\{\mathrm{id}_{A\to A_i}\}_{i=1}^n)}{2R(\{\mathrm{id}_{A\to A_i}\}_{i=1}^n)}=1,$$
--   and consequently, for every $c>2$, there is a dimension $d\ge1$ for which $E(\{\mathrm{id}_{A\to A_i}\}_{i=1}^n)<c\,R(\{\mathrm{id}_{A\to A_i}\}_{i=1}^n)$: no constant larger than $2$ can replace the coefficient $2$ in the lower bound of Theorem 1 for all families of channels.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: A d-dimensional, A_i systems of the same dimension as A → every A_i is a copy of A (the family `idFamily A n`), d = `Fintype.card A`; reason: a system of dimension d is determined up to isomorphism by d, and id_{A→A_i} is the identity under that identification
--   - encoding: R and E defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - reading: "the coefficient 2 cannot be universally improved" → for every c > 2 the identity family on ℂ^d (some d ≥ 1) has E < c·R; reason: the paper derives the claim from the limit; it is the negation of "c·R ≤ E for every family", witnessed by identity channels
--   - encoding: lim_{d→∞} of E/(2R) → `Filter.Tendsto` along `atTop` on d ∈ ℕ, the system being `Fin d`; reason: the finitely many small d (where R may vanish) do not affect the limit
-- source:
--   arXiv:2605.11924v3, Section 4.1, asymptotic optimality of the coefficient 2, p. 6

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Section 4.1, asymptotic optimality of the coefficient 2**, p. 6. For
`n ≥ 2` identity channels on `ℂ^d`, `E/(2R) → 1` as `d → ∞`; consequently for every `c > 2` some
family of channels has `E < c R`, so the coefficient `2` of the lower bound in Eq. (3) cannot be
universally improved. -/
theorem coefficient_two_optimal (n : ℕ) (hn : 2 ≤ n) :
    Filter.Tendsto (fun d : ℕ => minTotalError (idFamily (Fin d) n) / (2 * RoI (idFamily (Fin d) n)))
        Filter.atTop (nhds 1) ∧
      ∀ c : ℝ, 2 < c → ∃ d : ℕ, 1 ≤ d ∧
        minTotalError (idFamily (Fin d) n) < c * RoI (idFamily (Fin d) n) := by sorry

end IncompatRoI
