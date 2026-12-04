-- Prove2me | Theorems.hex_dc.hex_f8.Thm_AdlerVonStengel2026_vs_remark
-- name    : AdlerVonStengel2026.vs_remark
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-03T15:40:11.98693+00:00
-- url     : https://prove2.me/theorems/dcf8261c-5370-58ce-be63-49233de763b7
-- title:
--   Remark 1: the last row is tight at positive value
-- statement:
--   Under the hypotheses of Theorem 3 with $v>0$, every column equilibrium $(p,t)$ of $F_M$ satisfies $\mathbf1^\top p-Mt=v$, $t=(1-v)/(M+1)$ and $v/t=w^*$; $(p/t,v/t)$ is an optimum of the modified Phase I program $\widetilde P_M$ and lies on the face $\mathbf1^\top z-w=M$, while $\mathbf1^\top\bar z-w^*<M$; and $\mathbf1^\top(p/t)=M+w^*>M$, so $p/t$ is not feasible for $P_M$ with any $w$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 4, Remark after Theorem 3

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem vs_remark {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (zb : Idx m n → ℝ) (ws : ℝ) (hopt : IsPMOpt A b c M zb ws)
    (hstrict : ∑ i, zb i < M) (v : ℝ) (hv : IsValue (Fmat A b c M) v) (hvpos : 0 < v)
    (a : Option (Idx m n) → ℝ) (ha : ColGuarantees (Fmat A b c M) a v) :
    ∑ i, a (some i) - M * a none = v ∧ a none = (1 - v) / (M + 1) ∧ v / a none = ws ∧
    IsPMtOpt A b c M (fun i => a (some i) / a none) (v / a none) ∧
    ∑ i, a (some i) / a none - v / a none = M ∧ ∑ i, zb i - ws < M ∧
    ∑ i, a (some i) / a none = M + ws ∧ M < ∑ i, a (some i) / a none ∧
    ∀ w, ¬ PMFeas A b c M (fun i => a (some i) / a none) w := by sorry

end AdlerVonStengel2026
