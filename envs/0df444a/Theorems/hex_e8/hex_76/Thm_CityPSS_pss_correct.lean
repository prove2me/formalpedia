-- Prove2me | Theorems.hex_e8.hex_76.Thm_CityPSS_pss_correct
-- name    : CityPSS.pss_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.97597+00:00
-- url     : https://prove2.me/theorems/e87627a4-4ff2-5e1d-b528-0fb2ebbef429
-- title:
--   Correctness of PSS
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$, $R_s$ an additive group, and $\mathrm{enc}:G\to W\times R_s\times\Gamma$ a bijection. For all functions $h:M\times R_s\to W$, $g=(g_1,g_2):W\to R_s\times\Gamma$, every message $m$ and every salt $r$, the PSS signature $\sigma=f^{-1}\big(\mathrm{enc}^{-1}(w,\,g_1(w)+r,\,g_2(w))\big)$ with $w=h(m,r)$ is accepted by PSS verification on $m$, and the salt recovered by verification, $r^*-g_1(w)$ where $\mathrm{enc}(f(\sigma))=(w,r^*,\gamma)$, equals $r$.
-- source:
--   M. Bellare, P. Rogaway, The exact security of digital signatures: how to sign with RSA and Rabin, EUROCRYPT 1996, https://doi.org/10.1007/3-540-68339-9_34 (full version: https://cseweb.ucsd.edu/~mihir/papers/exactsigs.html), Section 4 (the scheme PSS)

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **Correctness of PSS (BR96, Section 4).** For all random oracles `h, g`, messages `m`
and salts `r`, the PSS signature of `m` with salt `r` verifies, and verification recovers
the salt `r`. -/
theorem pss_correct {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {M Rs W Γ : Type} [AddCommGroup Rs] (f : G ≃* G) (enc : G ≃ W × Rs × Γ)
    (h : M × Rs → W) (g : W → Rs × Γ) (m : M) (r : Rs) :
    pssVerify f enc h g m (pssSign f enc h g m r) ∧
      (enc (f (pssSign f enc h g m r))).2.1 - (g (enc (f (pssSign f enc h g m r))).1).1 = r := by
  sorry

end CityPSS
