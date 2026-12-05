-- Prove2me | Theorems.hex_f0.hex_ce.Thm_WeilConjectures_Etale_levelSection_restrict
-- name    : WeilConjectures.Etale.levelSection_restrict
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:58.700075+00:00
-- url     : https://prove2.me/theorems/f0ce3974-7902-595f-acc3-05f17654e3a5
-- title:
--   Level sections are compatible with restriction
-- statement:
--   Let $A$ be a ring, $U\subseteq\operatorname{Spec}A[[t]]$ open and $E$ an étale $U$-scheme. For $m\ge0$, $U_m$ (Lean `level U m`) is $U\times_{\operatorname{Spec}A[[t]]}\operatorname{Spec}A[[t]]/(t^{m+1})$, with its inclusion into $U$ and its projection to $\operatorname{Spec}A[[t]]/(t^{m+1})$; a level $m$ trivialization of rank $r$ (Lean `Trivialization U E r m`) is an isomorphism of étale $U_m$-schemes $E\times_UU_m\cong\coprod^rU_m$, `restrictTrivialization` restricts it to a lower level, and `levelSection` gives its $r$ sections $U_m\to E$. For $m\le n$ and a level $n$ trivialization $e$, the sections of its restriction to level $m$ are the sections of $e$ composed with $U_m\to U_n$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.4 and its proof, pp. 61–62 (PDF pp. 66–67). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.levelSection_restrict (U : (Spec (.of (PowerSeries A))).Opens) (E : U.toScheme.Etale)
    (r : ℕ) {m n : ℕ} (h : m ≤ n) (e : Trivialization U E r n) (i : Fin r) :
    levelSection U E r m (restrictTrivialization U E r h e) i =
      levelTransition U h ≫ levelSection U E r n e i := by sorry
