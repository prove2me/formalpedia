-- Prove2me | Theorems.hex_e6.hex_8e.Thm_WeilConjectures_ArtinApprox_apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv
-- name    : WeilConjectures.ArtinApprox.apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:43.615811+00:00
-- url     : https://prove2.me/theorems/e68ede07-cf02-57c7-a9aa-5207318225d3
-- title:
--   `T_K'` gives approximation in $K\langle x\rangle$ through a completion isomorphism
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. For a field $K$ and $n\in\mathbb N$, $K\langle x\rangle$ (Lean `AlgPS K n`) is the henselization of the pair $(K[x_1,\dots,x_n],(x_1,\dots,x_n))$, the ring of algebraic power series, and $\iota:K\langle x\rangle\to K[[x]]$ (Lean `toMvPowerSeries`) the canonical map. Given `T_K' K n` and a ring isomorphism $\widehat{K\langle x\rangle}\cong K[[x]]$ compatible with $\iota$, `APIdealPolyCoeffs K n` holds.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.2, p. 44 (Numdam PDF p. 23). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Theorem 2.16 (algebraic Artin approximation), p. 26. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_ce.hex_e6.Def_WeilConjectures_ArtinApprox_AlgPSHeavy3
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Mathlib
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS

open WeilConjectures
open WeilConjectures.ArtinApprox
set_option backward.isDefEq.respectTransparency false
open IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization
universe u
variable {K : Type u} [Field K] {n N : ℕ}
variable (K n)
variable {K n}

theorem WeilConjectures.ArtinApprox.apIdealPolyCoeffs_of_T_K_prime_of_ringEquiv (h : T_K' K n)
    (e : AlgPSCompletion K n ≃+* MvPowerSeries (Fin n) K)
    (he : ∀ a, e (algebraMap _ _ a) = toMvPowerSeries K n a) : APIdealPolyCoeffs K n := by sorry
