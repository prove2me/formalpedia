-- Prove2me | Theorems.hex_eb.hex_83.Thm_WeilConjectures_Etale_locallyProjective_of_finite_source
-- name    : WeilConjectures.Etale.locallyProjective_of_finite_source
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:42.878982+00:00
-- url     : https://prove2.me/theorems/eb837b79-01b3-5a8e-baa2-23f99ef186a1
-- title:
--   A morphism with finite source over a field and separated target of finite type is locally projective
-- statement:
--   Let $K$ be a field, $s:Q\to\operatorname{Spec}K$ separated and locally of finite type, and $\zeta:Z\to Q$ such that $s\circ\zeta$ is finite. Then $\zeta$ is locally projective over $K$ (`LocallyProjective K ζ`). No finiteness or affineness of $Q$ is assumed.
--   `LocallyProjective K p` means that, locally on the target, $p$ is a closed subscheme of a projective space over the spectrum of a finitely generated $K$-algebra.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.21.11 (tag 01KT), p. 42; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.44.9 (tag 02V6, base change of a locally projective morphism), p. 103. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

theorem WeilConjectures.Etale.locallyProjective_of_finite_source (K : Type) [Field K] {Z Q : Scheme.{0}} (ζ : Z ⟶ Q)
    (s : Q ⟶ Spec (.of K)) [IsFinite (ζ ≫ s)] [LocallyOfFiniteType s] [IsSeparated s] :
    LocallyProjective K ζ := by sorry
