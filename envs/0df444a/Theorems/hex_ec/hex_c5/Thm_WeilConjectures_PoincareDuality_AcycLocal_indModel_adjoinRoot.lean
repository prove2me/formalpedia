-- Prove2me | Theorems.hex_ec.hex_c5.Thm_WeilConjectures_PoincareDuality_AcycLocal_indModel_adjoinRoot
-- name    : WeilConjectures.PoincareDuality.AcycLocal.indModel_adjoinRoot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:35:19.871093+00:00
-- url     : https://prove2.me/theorems/ecc58f9a-e1dd-51d2-a958-dc34ff37b933
-- title:
--   Ind-étale models are stable under adjoining a root
-- statement:
--   If $B$ has an ind-étale model of finite type over a field and $g\in B[X]$ is monic, so does $B[X]/(g)$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé XV (M. Artin), proof of Théorème 2.1, pp. 127–128 (PDF pp. 134–135): reduction to a rational point of the fibre and to the henselization of an algebra of finite type over ℤ. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e5.hex_bf.Def_WeilConjectures_PoincareDuality_AcycLocalUnits

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.AcycLocal
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.Normalization

theorem WeilConjectures.PoincareDuality.AcycLocal.indModel_adjoinRoot {B : Type} [CommRing B] (hB : IndModel B) (g : Polynomial B)
    (hg : g.Monic) : IndModel (AdjoinRoot g) := by sorry
