-- Prove2me | Theorems.hex_ef.hex_c8.Thm_QCTradeoff_prop_3_4
-- name    : QCTradeoff.prop_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:43.129477+00:00
-- url     : https://prove2.me/theorems/efc82ae2-2d23-5d9d-ab72-1f4801d23006
-- title:
--   Proposition 3.4 — at most $m+1$ classical values suffice in $M(E,R)$
-- statement:
--   Let $E$ be a valid ensemble with $m=|\iota|$ states. In the definition (43) of $M(E,R)$ it suffices to consider encodings (41) with at most $m+1$ values of $j$:
--   $$M(E,R)=\inf\{S(A:B|C):\ p(\cdot|\cdot):\iota\to J,\ |J|\le m+1,\ S(A:C)\le R\}.$$
--
--   Differences from the source:
--   - encoding: "m is the number of states in E" → m = |ι|, the number of labels (repetitions counted); reason: the paper's ensembles are indexed families {ϕ_i, p_i}_{i∈I} and m = |I| (Appendix A.2: "let i ∈ {1, …, m}")
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 3.4, p. 14

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Proposition 3.4** (arXiv:quant-ph/0204038v1, p. 14). In the definition (43) of `M(E, R)` it
suffices to consider encodings (41) with at most `m + 1` values of `j`, `m = |ι|` the number of states
of `E`. -/
theorem prop_3_4 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (R : ℝ) :
    Mfun E R = sInf {x : ℝ | ∃ (k : ℕ) (_ : k ≤ Fintype.card ι + 1) (ch : ι → Fin k → ℝ),
      IsStochastic ch ∧ perfAC E ch ≤ R ∧ x = perfABgC E ch} := by sorry

end QCTradeoff
