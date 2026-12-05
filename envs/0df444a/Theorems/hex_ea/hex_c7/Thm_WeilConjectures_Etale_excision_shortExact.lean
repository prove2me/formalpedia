-- Prove2me | Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
-- name    : WeilConjectures.Etale.excision_shortExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:58.084658+00:00
-- url     : https://prove2.me/theorems/eac7b3a2-580b-5f35-a844-e254c12f6ece
-- title:
--   The excision sequence for a closed immersion is short exact
-- statement:
--   Let $i:Z\to X$ be a closed immersion of schemes (universe $u$) and $j:U\to X$ the inclusion of the open complement. For every abelian sheaf $F$ on $X_{ét}$, the sequence
--   $$0\to j_!j^{*}F\to F\to i_*i^{*}F\to 0$$
--   (counit of $j_!\dashv j^{*}$, unit of $i^{*}\dashv i_*$) is a short exact sequence of abelian sheaves.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$ for a closed subscheme and its open complement, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem WeilConjectures.Etale.excision_shortExact (F : SmallEtaleAbelianSheaf X) : (excisionComplex i F).ShortExact := by sorry
