-- Prove2me | Theorems.hex_e6.hex_97.Thm_WeilConjectures_Etale_shriekGenMap_aug_eq_etaleAug
-- name    : WeilConjectures.Etale.shriekGenMap_aug_eq_etaleAug
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:13:08.410573+00:00
-- url     : https://prove2.me/theorems/e697e491-d2d6-5c75-943e-6916607aeb1a
-- title:
--   The generator map is the augmentation up to canonical identifications
-- statement:
--   For an étale $j:V\to U$ and a prime $\ell$, $\Lambda_j=j_!j^*\Lambda$ with $\Lambda=\mathbb Z/\ell^{\nu+1}$; for $g$ étale over $V$, $\Lambda_{j\circ g}\to\Lambda_j$ is the induced map (the counit of $g_!\dashv g^*$). $\Lambda_J\cong J_!\Lambda$ denotes the canonical identification of the generator with the extension by zero of the constant sheaf, and $\mathrm{aug}_J:J_!\Lambda\to\Lambda$ the augmentation (counit). Let $J:W_0'\to W'$ and $g:V\to W_0'$ be étale. There is an isomorphism $\theta:\Lambda_{J\circ g}\cong(J\circ g)_!\Lambda_V$ such that $(\Lambda_{J\circ g}\to\Lambda_J)$ followed by $\Lambda_J\cong J_!\Lambda$ and $\mathrm{aug}_J$ equals $\mathrm{aug}_{J\circ g}\circ\theta$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_88.Def_WeilConjectures_PoincareDuality_FundSuccEtaleLoc

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.Etale.TorsionColim (zmodAb)

theorem WeilConjectures.Etale.shriekGenMap_aug_eq_etaleAug (ℓ : ℕ) [Fact ℓ.Prime]
    {W' W₀' V : Scheme.{0}} (J : W₀' ⟶ W') [AlgebraicGeometry.Etale J]
    (g : V ⟶ W₀') [AlgebraicGeometry.Etale g] (ν : ℕ) :
    ∃ θ : shriekGen ℓ (g ≫ J) ν ≅ (shriek (g ≫ J)).obj (const V (zmodAb.{0} (ℓ ^ (ν + 1)))),
      shriekGenMap ℓ J g ν ≫ (shriekGenIso ℓ J ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso J).inv ≫
          (genShriekIso J (ℓ ^ (ν + 1)) (termObj W₀')).hom ≫
          (shriek J).map (genTermIso W₀' (ℓ ^ (ν + 1))).hom ≫ etaleAug J (zmodAb (ℓ ^ (ν + 1))) =
        θ.hom ≫ etaleAug (g ≫ J) (zmodAb (ℓ ^ (ν + 1))) := by sorry
