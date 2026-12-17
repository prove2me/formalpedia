-- Prove2me | Theorems.hex_fa.hex_8d.Thm_ParSparseBlossom_proposition_S36
-- name    : ParSparseBlossom.proposition_S36
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:02.530605+00:00
-- url     : https://prove2.me/theorems/fa8d70ab-14f5-5684-9327-171a31740446
-- title:
--   Proposition S36 — the finite-size schedule is well defined: $\varphi_k\ge\bar\varphi_k\ge\varphi_{\min}$
-- statement:
--   Fix $0<\varphi_{\min}<1$, $0<q<1$ and $w_{\max}>0$, and run the finite-size parameter schedule (S285)-(S292). For every $k\ge1$, $\varphi_k\ge\bar\varphi_k\ge\varphi_{\min}$ (actual $\varphi_k$ of (S291), target $\bar\varphi_k$ of (S285)), and the set of admissible positive integers $b$ at level $k$ ($b\ge d^V_k$, $\varphi_k>2d^V_k/b$, $\Phi_{k+1}(b)\ge\bar\varphi_{k+1}$) is nonempty, so the smallest admissible value exists.
--
--   Differences from the source:
--   - reading: w_max, the largest edge weight → any w_max > 0; reason: edge weights are positive (S1); the schedule uses only the number w_max
--   - reading: Algorithm 3 (p. 13) "smallest integer"; Sec. S11 (S288) "smallest positive integer" → smallest positive integer; reason: both agree since b ≥ d^V_k ≥ w_max + 1 > 0
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Proposition S36, p. 45

import Mathlib
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

/-- Proposition S36 (arXiv:2609.12262v1, p. 45), well-definedness of the finite-size parameter
schedule: for `0 < φ_min < 1`, `0 < q < 1` and `w_max > 0`, the recursively generated sequences
satisfy `φ_k ≥ φ̄_k ≥ φ_min` for every `k ≥ 1` (actual `φ_k` (S291), target `φ̄_k` (S285)), and at every
level the set of admissible positive integers `b^V_k` ((S288)-(S290)) is nonempty, so the smallest
admissible value exists. -/
theorem proposition_S36 (φmin q wmax : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hw : 0 < wmax) :
    ∀ k : ℕ, 1 ≤ k →
      phiTarget φmin q k ≤ schedPhi φmin q wmax k ∧ φmin ≤ phiTarget φmin q k ∧
      ∃ b : ℕ, 0 < b ∧
        SchedAdmissible φmin q k (schedD φmin q wmax k) (schedPhi φmin q wmax k) b := by sorry

end ParSparseBlossom
