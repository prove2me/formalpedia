-- Prove2me | Theorems.hex_de.hex_40.Thm_LeeYangGap_SpectralGap_connected_lipschitz
-- name    : LeeYangGap.SpectralGap.connected_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:07.290371+00:00
-- url     : https://prove2.me/theorems/de405139-5238-456e-b53f-ad1d4e2f7c7d
-- title:
--   The exact correlator is $2\Gamma$-Lipschitz in imaginary time
-- statement:
--   Let $H$ be a Lee–Yang Hamiltonian, $h\ge0$, $\beta>0$, $S\subseteq[n]$ and $f_S(t)=\langle Z_S(0)Z_S(t)\rangle_\beta-\langle Z_S\rangle_\beta^2$. For all $t,t'\in[0,\beta]$,
--   $$|f_S(t)-f_S(t')|\le2\Gamma\,|t-t'|,\qquad\Gamma=3W+nh.$$
--
--   Indeed $f_S'(s)=\langle Z_S(0)[Z_S,H_h](s)\rangle_\beta$ and the tracial Hölder inequality gives $|f_S'(s)|\le2\|H_h\|\le2\Gamma$; this is the first estimate Eq. (37) in the proof of Theorem 10.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Theorem 10, Eq. (37)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem connected_lipschitz {n : ℕ} (B : System n) (hLY : IsLeeYang B) (h : ℝ) (hh : 0 ≤ h)
    (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (t t' : ℝ) (ht : 0 ≤ t) (htβ : t ≤ β)
    (ht' : 0 ≤ t') (ht'β : t' ≤ β) :
    ‖connected B h β S t - connected B h β S t'‖ ≤ 2 * gamma B h * |t - t'| := by sorry
end LeeYangGap.SpectralGap
