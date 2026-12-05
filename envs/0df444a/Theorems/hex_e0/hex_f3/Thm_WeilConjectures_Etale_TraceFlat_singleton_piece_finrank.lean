-- Prove2me | Theorems.hex_e0.hex_f3.Thm_WeilConjectures_Etale_TraceFlat_singleton_piece_finrank
-- name    : WeilConjectures.Etale.TraceFlat.singleton_piece_finrank
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:34.634454+00:00
-- url     : https://prove2.me/theorems/e0f3abda-82b9-53df-95c4-8ffb181d122e
-- title:
--   The rank of an open singleton of a finite algebra is the point weight
-- statement:
--   Let $K$ be algebraically closed and $B$ a finite artinian $K$-algebra (universe $0$). For an open immersion $P\to\operatorname{Spec}B$ onto the single point of a $K$-point $\beta$, the rank of $P\to\operatorname{Spec}K$ is the weight of $\beta$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open AlgebraicGeometry CategoryTheory
variable {B : Type} [CommRing B] [IsArtinianRing B]

theorem WeilConjectures.Etale.TraceFlat.singleton_piece_finrank {K : Type} [Field K] [IsAlgClosed K] [Algebra K B]
    [Module.Finite K B] {P : Scheme.{0}} (i : P ⟶ Spec (.of B)) [IsOpenImmersion i]
    (β : B →ₐ[K] K) (hi : Set.range i = {pointPrimeEquiv K B β}) :
    (i ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))).finrank default = pointWeight β := by sorry
