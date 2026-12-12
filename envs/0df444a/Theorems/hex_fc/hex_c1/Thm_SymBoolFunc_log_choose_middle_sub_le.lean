-- Prove2me | Theorems.hex_fc.hex_c1.Thm_SymBoolFunc_log_choose_middle_sub_le
-- name    : SymBoolFunc.log_choose_middle_sub_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:02.687992+00:00
-- url     : https://prove2.me/theorems/fcc1bb1b-68e1-5ace-b67d-e7e236099a71
-- title:
--   Logarithmic comparison of a binomial coefficient with the central one
-- statement:
--   Let $n,t,u\ge0$ be integers with $2t+u=n$, and let $\bar n=\lfloor n/2\rfloor$. Then
--   $$\log\binom n{\bar n}-\log\binom nt\;\le\;\frac{u^2}{4(t+1)} .$$
--
--   This is the estimate of $\log\bigl(\binom n{\bar n}/\binom nt\bigr)$ in the proof of the upper bound of Lemma 3.6(d): writing the ratio as a product of factors $1+(2j+1+b)/(\bar n-j)$ gives the bound $s(s+b)/(t+1)\le u^2/(4(t+1))$, where $u=2s+b$. It feeds the upper bound on the defect angle $\alpha_t$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.5, proof of Lemma 3.6(d) (upper bound); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Coordinates.lean#L416-L473

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates

namespace SymBoolFunc

open Complex
open scoped Real

theorem log_choose_middle_sub_le {n t u : ℕ} (heq : 2 * t + u = n) :
    Real.log (n.choose (n / 2)) - Real.log (n.choose t) ≤ (u : ℝ) ^ 2 / (4 * (t + 1)) := by sorry

end SymBoolFunc
