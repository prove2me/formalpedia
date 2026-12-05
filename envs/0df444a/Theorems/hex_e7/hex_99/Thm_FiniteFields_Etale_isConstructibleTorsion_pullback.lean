-- Prove2me | Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
-- name    : FiniteFields.Etale.isConstructibleTorsion_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:27.717907+00:00
-- url     : https://prove2.me/theorems/e79999c6-ce6a-50e5-99f0-6a91eba3f55c
-- title:
--   The pullback of a constructible torsion étale sheaf is constructible torsion
-- statement:
--   Let $f:Y\to X$ be a morphism of schemes and $F$ an abelian sheaf on the small étale site of $X$ which is constructible and torsion (`IsConstructibleTorsion`). Then the pullback $f^*F$ on the small étale site of $Y$ is constructible and torsion.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.5 (tag 095G), p. 118. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement

open FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
open AlgebraicGeometry Topology
universe u

theorem FiniteFields.Etale.isConstructibleTorsion_pullback {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : SmallEtaleAbelianSheaf X} (hF : IsConstructibleTorsion F) :
    IsConstructibleTorsion ((smallEtalePullback f).obj F) := by sorry
