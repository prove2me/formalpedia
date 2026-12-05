-- Prove2me | Theorems.hex_e6.hex_58.Thm_WeilConjectures_Etale_isConstructibleTorsion_shriek_shriekGen
-- name    : WeilConjectures.Etale.isConstructibleTorsion_shriek_shriekGen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:32.185466+00:00
-- url     : https://prove2.me/theorems/e658585a-83b9-5764-9451-fff5d1407dc3
-- title:
--   $e_!j_!\Lambda$ is constructible
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). Let $X$ be locally noetherian and $e:W\to X$, $j:V\to W$ étale, separated and quasi-compact. Then $e_!\Lambda_j$ is a constructible torsion sheaf on $X$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.1 (tag 03S8), p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.isConstructibleTorsion_shriek_shriekGen (ℓ : ℕ) [Fact ℓ.Prime]
    {X W V : Scheme.{0}} (e : W ⟶ X) [Etale e] [IsSeparated e] [QuasiCompact e]
    (j : V ⟶ W) [Etale j] [IsSeparated j] [QuasiCompact j] [IsLocallyNoetherian X] (ν : ℕ) :
    IsConstructibleTorsion
      ((WeilConjectures.Etale.shriek e).obj (WeilConjectures.PoincareDuality.shriekGen ℓ j ν)) := by sorry
