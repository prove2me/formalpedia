-- Prove2me | Theorems.hex_fa.hex_63.Thm_CityLMW_interp_spec
-- name    : CityLMW.interp_spec
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.57746+00:00
-- url     : https://prove2.me/theorems/fa636159-6211-5024-8474-385896838df2
-- title:
--   Lemma 2.2 — multivariate interpolation over $\mathbb F_d$
-- statement:
--   For a prime $d$ and every $y:\mathbb F_d^m\to\mathbb F_d$, the polynomial $\mathrm{interp}(y)$ has individual degree $<d$ in every variable, satisfies $\mathrm{interp}(y)(x)=y(x)$ for all $x\in\mathbb F_d^m$, and is the unique polynomial with both properties.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Lemma 2.2, p. 14 (proof in Appendix B); existence and uniqueness only, the quasi-linear algorithm is not formalized

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

open MvPolynomial

/-- **Lemma 2.2 (multivariate interpolation).** For a prime `d`, every function
`y : 𝔽_d^m → 𝔽_d` is the evaluation map of the polynomial `interp y`, which has individual
degree `< d` in every variable, and `interp y` is the unique polynomial with both properties. -/
theorem interp_spec (d m : ℕ) [Fact d.Prime] (y : (Fin m → ZMod d) → ZMod d) :
    IndivDegLT d (interp y) ∧ (∀ x, eval x (interp y) = y x) ∧
      ∀ g : MvPolynomial (Fin m) (ZMod d), IndivDegLT d g → (∀ x, eval x g = y x) →
        g = interp y := by sorry

end CityLMW
