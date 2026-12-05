-- Prove2me | Theorems.hex_f4.hex_ff.Thm_WeilConjectures_Etale_compactH_surjective_of_epi_torsion
-- name    : WeilConjectures.Etale.compactH_surjective_of_epi_torsion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:08.870072+00:00
-- url     : https://prove2.me/theorems/f4ffd88d-2df1-5ed7-93d3-2a2f3a1a93e6
-- title:
--   Top-degree compactly supported cohomology is right exact on torsion sheaves
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $j:U\to P$ open, $p:P\to\operatorname{Spec}K$ proper and locally projective with $pj$ smooth of relative dimension $d$, and $u:F\to G$ an epimorphism of sheaves on $U$ with $\ell^NF=0$. Then $H^{2d}(P,j_!F)\to H^{2d}(P,j_!G)$ is surjective.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter II, 1.11, p. 143; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.8.1, pp. 224–225. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.compactH_surjective_of_epi_torsion (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hp : LocallyProjective K p) (d : ℕ)
    [SmoothOfRelativeDimension d (j ≫ p)] {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (N : ℕ) (hN : ℓ ^ N • 𝟙 F = 0) :
    Function.Surjective ((compactH j (2 * d)).map u) := by sorry
