-- Prove2me | Theorems.hex_ed.hex_ca.Thm_WeilConjectures_Etale_isIso_sigmaDesc_of_formalSections
-- name    : WeilConjectures.Etale.isIso_sigmaDesc_of_formalSections
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:06.911698+00:00
-- url     : https://prove2.me/theorems/edcafe68-53f1-5804-b6da-a4256b4a0479
-- title:
--   $r$ sections extending a level zero trivialization trivialize $E$
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. Let $A$ be a noetherian integrally closed domain, $E$ finite étale over $U$, $U_0$ nonempty, $e_0$ a level $0$ trivialization of rank $r$, and $\sigma_1,\dots,\sigma_r$ sections of $E\to U$ extending the sections of $e_0$. Then $\coprod^rU\to E$ induced by the $\sigma_i$ is an isomorphism.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Proposition 6.1 (tag 024T) and Theorem 6.2 (tag 024U), p. 6. P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_c4.hex_73.Def_WeilConjectures_Etale_FormalCoverTrivializations_CompatibleNilpotentCoverTrivializations
import Definitions.hex_e6.hex_23.Def_WeilConjectures_Etale_LevelSectionRestrictDefs

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.FormalCoverTrivializations

theorem WeilConjectures.Etale.isIso_sigmaDesc_of_formalSections {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A]
    (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale) (r : ℕ) [IsFinite E.hom]
    (h0 : Nonempty (level U 0)) (e0 : Trivialization U E r 0)
    (σ : Fin r → (U.toScheme ⟶ E.left)) (hσ : ∀ i, σ i ≫ E.hom = 𝟙 _)
    (hσ0 : ∀ i, levelInclusion U 0 ≫ σ i = levelSection U E r 0 e0 i) :
    IsIso (Sigma.desc σ) := by sorry
