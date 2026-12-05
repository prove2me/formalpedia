-- Prove2me | Theorems.hex_e1.hex_62.Thm_WeilConjectures_Etale_exists_formalSections
-- name    : WeilConjectures.Etale.exists_formalSections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:58.628353+00:00
-- url     : https://prove2.me/theorems/e1625475-ffa0-5069-ab42-1adf5402b36a
-- title:
--   Compatible trivializations give sections of $E\to U$
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Under the same hypotheses, and if $E\cong\operatorname{Spec}\Gamma(E,\mathcal O)\times_{\operatorname{Spec}A[[t]]}U$, there are sections $\sigma_1,\dots,\sigma_r$ of $E\to U$ whose restrictions to $U_0$ are the sections of $e_0$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.exists_formalSections (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) (e : ∀ m, Trivialization U E r m)
    (he : ∀ (m n : ℕ) (h : m ≤ n), restrictTrivialization U E r h (e n) = e m)
    (hθ : ∀ m, Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (powerQuotient A m))).inv ≫
      (levelQuotientProjection U m).appTop))
    (hcart : IsPullback E.left.toSpecΓ E.hom (sectionCoverMap (E.hom ≫ U.ι)) U.ι) :
    ∃ σ : Fin r → (U.toScheme ⟶ E.left),
      (∀ i, σ i ≫ E.hom = 𝟙 _) ∧ ∀ i, levelInclusion U 0 ≫ σ i = levelSection U E r 0 (e 0) i := by sorry
