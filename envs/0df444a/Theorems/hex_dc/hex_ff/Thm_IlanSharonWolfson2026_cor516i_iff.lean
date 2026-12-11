-- Prove2me | Theorems.hex_dc.hex_ff.Thm_IlanSharonWolfson2026_cor516i_iff
-- name    : IlanSharonWolfson2026.cor516i_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:53:57.433564+00:00
-- url     : https://prove2.me/theorems/dcff960b-97a0-5c81-91e2-7aa40aec96de
-- title:
--   Corollary 5.1.6(i): with $\gcd(K,g)=1$, hiding $K-1$ copies forces $p_a=1/K$
-- statement:
--   For $K\ge1$, $g\ge1$ with $\gcd(K,g)=1$ and weights $p_a\ge0$, $\sum_ap_a=1$: the key with angles $2\pi a/K$ hides $K-1$ copies if and only if $p_a=1/K$ for every $a$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Corollary 5.1.6(i), last sentence

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem cor516i_iff {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (hcop : Nat.Coprime K g)
    (p : Fin K → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    Hides p (fun a : Fin K => 2 * Real.pi * a / K) (K - 1) g ↔ ∀ a, p a = 1 / K := by sorry

end IlanSharonWolfson2026
