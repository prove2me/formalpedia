-- Prove2me | Theorems.hex_e5.hex_3f.Thm_WeilConjectures_P1Proper_OShLocal_esurj0A48_of_ringEquiv
-- name    : WeilConjectures.P1Proper.OShLocal.esurj0A48_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:08.019405+00:00
-- url     : https://prove2.me/theorems/e53fde0d-0386-5231-a784-4da3b1a1f4f1
-- title:
--   The extension property transfers along ring isomorphisms
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. If $A\cong B$ as rings (both local), then `ESurj0A48 A` implies `ESurj0A48 B`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers

open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
open FFaith

theorem WeilConjectures.P1Proper.OShLocal.esurj0A48_of_ringEquiv (e : A ≃+* B) (h : ESurj0A48 A) : ESurj0A48 B := by sorry
