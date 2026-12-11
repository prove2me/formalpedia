-- Prove2me | Theorems.hex_f1.hex_f6.Thm_IlanSharonWolfson2026_thm514i
-- name    : IlanSharonWolfson2026.thm514i
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:51:55.307316+00:00
-- url     : https://prove2.me/theorems/f1f6c933-a509-5ac6-b371-b920f4113511
-- title:
--   Theorem 5.1.4(i): a key hides $t$ copies iff $\hat\mu(1)=\dots=\hat\mu(t)=0$
-- statement:
--   Let a phase key have $M$ labels with real weights $p_k$ and angles $\alpha_k$, carriers of $g\ge1$ qubits, factors $z_k=e^{ig\alpha_k}$ and moments $\hat\mu(q)=\sum_kp_kz_k^q$; the key hides $t$ copies when $\sigma_t(\varphi)$ does not depend on $\varphi$. The key hides $t$ copies if and only if $\hat\mu(q)=0$ for $q=1,\dots,t$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.4(i)

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem thm514i {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g) :
    Hides p α t g ↔ ∀ q : ℕ, 1 ≤ q → q ≤ t → moment p α g q = 0 := by sorry

end IlanSharonWolfson2026
