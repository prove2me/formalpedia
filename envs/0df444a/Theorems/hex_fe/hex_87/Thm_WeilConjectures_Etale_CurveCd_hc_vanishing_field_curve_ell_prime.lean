-- Prove2me | Theorems.hex_fe.hex_87.Thm_WeilConjectures_Etale_CurveCd_hc_vanishing_field_curve_ell_prime
-- name    : WeilConjectures.Etale.CurveCd.hc_vanishing_field_curve_ell_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:50:47.62616+00:00
-- url     : https://prove2.me/theorems/fe876d03-5ac3-55a0-b54c-bd8701fbd097
-- title:
--   Vanishing of the cohomology of an extension by zero above twice the dimension, in dimension at most one
-- statement:
--   Let $K$ be an algebraically closed field, $g:P\to\operatorname{Spec}K$ proper and $j:U\hookrightarrow P$ an open immersion (schemes in universe $0$). Let $d\le 1$ with $\dim U\le d$, let $\ell$ be an integer invertible in $K$, and $F$ a constructible torsion abelian sheaf on $U_{ét}$ killed by $\ell$. Then
--   $$H^r(P_{ét},j_!F)=0\qquad\text{for all }r>2d.$$
--   No primality of $\ell$ is assumed, and nothing is assumed on $P$ besides properness.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.11 (tag 03RT): torsion cohomology of a finite type scheme of dimension 1 over an algebraically closed field vanishes in degrees ≥ 3, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]
include g

theorem WeilConjectures.Etale.CurveCd.hc_vanishing_field_curve_ell_prime (d : ℕ) (hd1 : d ≤ 1) (hd : topologicalKrullDim U ≤ d)
    (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hℓF : ℓ • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by sorry
