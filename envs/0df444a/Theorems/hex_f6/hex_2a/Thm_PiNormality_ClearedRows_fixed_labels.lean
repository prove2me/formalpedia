-- Prove2me | Theorems.hex_f6.hex_2a.Thm_PiNormality_ClearedRows_fixed_labels
-- name    : PiNormality.ClearedRows.fixed_labels
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:14:35.991933+00:00
-- url     : https://prove2.me/theorems/f62a3b81-e08e-55c9-9961-5b6f59f354df
-- title:
--   Replacing antidiagonal indices by a fixed degree range
-- statement:
--   For a summand $f(l,k)$ vanishing whenever $l>L$, its sum over $l+k=s$ is the sum over $0\le l\le L$ of $f(l,s-l)$ for $l\le s$, with zero supplied for larger $l$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean#L135-L165

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedRows

theorem PiNormality.ClearedRows.fixed_labels (s L : ℕ) (f : ℕ → ℕ → ℂ)
    (hz : ∀ l k, L < l → f l k = 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, f p.1 p.2) =
      ∑ l ∈ Finset.range (L + 1), if l ≤ s then f l (s - l) else 0 := by sorry
