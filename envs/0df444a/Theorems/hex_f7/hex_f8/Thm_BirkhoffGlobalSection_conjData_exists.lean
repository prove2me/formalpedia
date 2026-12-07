-- Prove2me | Theorems.hex_f7.hex_f8.Thm_BirkhoffGlobalSection_conjData_exists
-- name    : BirkhoffGlobalSection.conjData_exists
-- status  : Proved
-- author  : @arleee
-- created : 2026-12-07T09:41:53.836182+00:00
-- url     : https://prove2.me/theorems/f7f84bee-25ea-5376-8b5b-55e4cd86bfc3
-- title:
--   Conjugacy data from an exit setup with rotational exit map
-- statement:
--   Let $X$ be an exit setup for a rounded positive elliptic rational disk, whose characteristic field points strictly outward on the collar $\rho_1\le|y|\le1$, and whose leaf exit map is a rotation, $e(\vartheta)=e^{is\vartheta}$ with $s\in\{1,-1\}$. Then there are conjugacy data $Q$ with
--   $$Q.X=X,\qquad Q.s=s .$$
--
--   Conjugacy data consist of a Lyapunov height function $F$ on the punctured disk, increasing along leaves, a diffeomorphism $P(u)=e^{F(u)}\Theta(u)$ of the open unit disk onto itself (with $\Theta$ the exit label of the leaf through $u$) together with its inverse $\Phi$, a band diffeomorphism near $K$ with its inverse, and the constants relating them. They are the coordinates in which the doubled disk becomes the standard sphere.
--
--   **Formalization Note** The structure is `Conj.ConjData q` from the definition `BirkhoffGlobalSection_ConjInterface`; the collar hypothesis is `Conj.Collar' X`.
-- source:
--   Baker–Etnyre, Rational linking and contact geometry, https://etnyre.math.gatech.edu/preprints/papers/ratlink.pdf, proof of Theorem 5.1 (pp. 10–13), p = 2: the characteristic foliation of the rational disk and its comparison with the standard model sphere

import Definitions.hex_00.hex_32.Def_BirkhoffGlobalSection_ConjInterface
open scoped ContDiff
open BirkhoffGlobalSection BirkhoffGlobalSection.DiskDyn BirkhoffGlobalSection.Rounding BirkhoffGlobalSection.Exit BirkhoffGlobalSection.Planar

namespace BirkhoffGlobalSection

theorem conjData_exists {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}
    {RS : RoundSetup C} {q : RS.Params} (X : ExitSetup q) (hcol : Conj.Collar' X) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (he : ∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)) :
    ∃ Q : Conj.ConjData q, Q.X = X ∧ Q.s = s := by
  sorry

end BirkhoffGlobalSection
