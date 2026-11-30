-- Prove2me | Theorems.hex_f7.hex_06.Thm_ExtremalForrelation_Nonadaptive_tv_muK_rhoK_le_of_good
-- name    : ExtremalForrelation.Nonadaptive.tv_muK_rhoK_le_of_good
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:46:58.731723+00:00
-- url     : https://prove2.me/theorems/f706b8cc-749b-55a8-9e27-fee92f7057b4
-- title:
--   For $r$-good $K$: $\|\mu_s(\cdot\mid K)-\rho(\cdot\mid K)\|_{TV}\le 4^{r+1}q/M$
-- statement:
--   Throughout, $n$ is a multiple of $4$, $m=n/2$ and $M=2^m$.
--
--   Fix a query set $Q$ with $q=|Q|$ points, an $m$-dimensional subspace $K\le\mathbb F_2^n$, an integer $r\ge1$ and a bit $s$. Assume that $K$ is $r$-good for $Q$ (Definition 6) and that
--
--   $$q\le\frac{M}{2\cdot4^{r+1}}.$$
--
--   Then the conditional transcript laws given $K$ satisfy
--
--   $$\|\mu_s(\cdot\mid K)-\rho(\cdot\mid K)\|_{TV}\le\frac{4^{r+1}q}{M}.$$
--
--   Here $\mu_s(\cdot\mid K)$ draws $\pi$ and $h$ uniformly and sets $\bar h$ by (1), while $\rho(\cdot\mid K)$ draws $\pi$, $h$ and $\bar h$ uniformly and independently. This is the bound on the second term in the proof of Theorem 3 (p. 20), obtained from identity (14), Lemma 9 and Lemma 11 with $\beta\le1/4$.
-- source:
--   Clément Canonne, Kenny Chen, Julian Mestre, The Quantumly Fast and the Classically Forrious, STOC 2027 submission #61 (October 2026), proof of Theorem 3, Section 3.7, p. 20 (display ‖μ_s(·|K) − ρ(·|K)‖_TV ≤ ½√(2β) ≤ 4^{r+1}q/M), using (14) p. 15, Lemma 9 p. 16, Lemma 11 p. 19. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/61.pdf

import Mathlib
import Definitions.hex_28.hex_e7.Def_ExtremalForrelation_Nonadaptive_Instance

open Classical

namespace ExtremalForrelation.Nonadaptive

theorem tv_muK_rhoK_le_of_good {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n))
    (K : Submodule (ZMod 2) (V n)) (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r)
    (hgood : IsGood Q r K) (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / (2 * 4 ^ (r + 1)))
    (s : ZMod 2) :
    tv (muK Q s K) (rhoK Q K) ≤ (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) := by sorry

end ExtremalForrelation.Nonadaptive
