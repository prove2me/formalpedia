-- Prove2me | Theorems.hex_f0.hex_9c.Thm_WeilConjectures_ArtinApprox_Formal_map_modByMonic_eq_zero
-- name    : WeilConjectures.ArtinApprox.Formal.map_modByMonic_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:52:00.649912+00:00
-- url     : https://prove2.me/theorems/f09c185b-2340-5773-818a-9716e5722d74
-- title:
--   Divisibility of embedded polynomials forces the image of the remainder to vanish
-- statement:
--   Let $K$ be a field, $\varphi:B\to K[[x_1,\dots,x_n]]$ a ring map and $A,H\in B[x_0]$ with $A$ monic and $\varphi(A)$ distinguished. If the image of $\varphi(A)$ in $K[[x_0,\dots,x_n]]$ (`embedPoly`) divides that of $\varphi(H)$, then $\varphi(H\bmod A)=0$.
-- source:
--   Auxiliary lemma of this formalization (Weierstrass division, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0f.hex_ed.Def_WeilConjectures_ArtinApprox_FormalWeierstrass

open WeilConjectures WeilConjectures.ArtinApprox
open WeilConjectures.ArtinApprox.Formal
open MvPowerSeries
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {P : Polynomial (MvPowerSeries (Fin n) K)}

theorem WeilConjectures.ArtinApprox.Formal.map_modByMonic_eq_zero {B : Type*} [CommRing B] (φ : B →+* MvPowerSeries (Fin n) K)
    {Agen H : Polynomial B} (hA : Agen.Monic)
    (hP : (Agen.map φ).IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    (hdvd : embedPoly K n (Agen.map φ) ∣ embedPoly K n (H.map φ)) :
    (H %ₘ Agen).map φ = 0 := by sorry
