-- Prove2me | Theorems.hex_de.hex_f0.Thm_StabExtentRank_corollary_5_4
-- name    : StabExtentRank.corollary_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:25.108893+00:00
-- url     : https://prove2.me/theorems/def05782-ce57-5506-ae6e-c15dfd583da4
-- title:
--   Corollary 5.4 — support uncertainty
-- statement:
--   For every nonzero $f:\mathbb F_2^n\to\mathbb C$ with quadratic-phase rank $R_2(f)\le k$, with the normalized norms of Section 2.4,
--   $$\|f\|_2^2\ge\frac{\|f\|_\infty^2}{B(k)},\qquad|\operatorname{supp}f|\ge\frac{2^n}{B(k)}.\tag{5.4}$$
--
--   A short linear combination of quadratic phases cannot be sparse.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 5.4, p. 19

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
import Definitions.hex_d7.hex_55.Def_StabExtentRank_Functions

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 5.4 (Support uncertainty; arXiv:2610.06819v1, p. 19). For every nonzero
`f : 𝔽₂^n → ℂ` with `R_2(f) ≤ k`, with the normalized norms of Section 2.4,
`‖f‖₂² ≥ ‖f‖_∞² / B(k)` and `|supp f| ≥ 2^n / B(k)` (eq. (5.4)). -/
theorem corollary_5_4 {n : ℕ} (f : (Fin n → ZMod 2) → ℂ) (hf : f ≠ 0) (k : ℕ)
    (hk : quadRank f ≤ k) :
    fnNormInf f ^ 2 / boundB k ≤ fnNorm2 f ^ 2 ∧
      (2 : ℝ) ^ n / boundB k ≤ ((fnSupp f).card : ℝ) := by sorry

end StabExtentRank
