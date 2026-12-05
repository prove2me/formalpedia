-- Prove2me | Theorems.hex_f8.hex_08.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_spec_overField
-- name    : WeilConjectures.Etale.TraceFlat.fibreWeight_spec_overField
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:42.392302+00:00
-- url     : https://prove2.me/theorems/f8081d56-1261-5ddc-8f5f-1f7066c3e8c0
-- title:
--   Fibre weights of a finite algebra over an algebraically closed field
-- statement:
--   Let $K$ be algebraically closed and $R$ a finite $K$-algebra (universe $0$). For a fibre point $t$ of $\operatorname{Spec}R\to\operatorname{Spec}K$ over the identity, its fibre weight equals the $K$-dimension of the localization of $R$ at the corresponding prime.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.fibreWeight_spec_overField {K R : Type} [Field K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [Module.Finite K R]
    (t : FibPt (Spec.map (CommRingCat.ofHom (algebraMap K R))) (𝟙 (Spec (.of K)))) :
    letI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K R))) :=
      (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    Module.finrank K (Localization.AtPrime (t.val default).asIdeal) =
      fibreWeight (Spec.map (CommRingCat.ofHom (algebraMap K R))) (𝟙 (Spec (.of K))) t := by sorry
