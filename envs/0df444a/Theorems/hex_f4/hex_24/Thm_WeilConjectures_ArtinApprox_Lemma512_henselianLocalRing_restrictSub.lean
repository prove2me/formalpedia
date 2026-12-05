-- Prove2me | Theorems.hex_f4.hex_24.Thm_WeilConjectures_ArtinApprox_Lemma512_henselianLocalRing_restrictSub
-- name    : WeilConjectures.ArtinApprox.Lemma512.henselianLocalRing_restrictSub
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:27.902067+00:00
-- url     : https://prove2.me/theorems/f4242042-2deb-5743-a46e-629be7eb6ae9
-- title:
--   The restriction of a henselian subalgebra is henselian
-- statement:
--   Let $R\subseteq K[[x_0,\dots,x_n]]$ be a henselian local $K$-subalgebra containing the $x_i$ whose maximal ideal consists of the series with zero constant term. Then `restrictSub R` (series in $x_1,\dots,x_n$ whose image lies in $R$) is a henselian local ring.
-- source:
--   G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Lemma512
open MvPowerSeries IsLocalRing
open WeilConjectures.ArtinApprox.Formal
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)} [hR : HenselianLocalRing R]

theorem WeilConjectures.ArtinApprox.Lemma512.henselianLocalRing_restrictSub
    (hmax : ∀ x : R, x ∈ @maximalIdeal R _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0) :
    HenselianLocalRing (restrictSub R) := by sorry
