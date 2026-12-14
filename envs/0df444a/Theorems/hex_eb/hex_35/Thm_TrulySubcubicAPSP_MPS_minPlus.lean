-- Prove2me | Theorems.hex_eb.hex_35.Thm_TrulySubcubicAPSP_MPS_minPlus
-- name    : TrulySubcubicAPSP.MPS_minPlus
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T02:30:56.497565+00:00
-- url     : https://prove2.me/theorems/eb35e011-7941-51a8-b99e-82e2b6b18c32
-- title:
--   Theorem m:main (integer) — min-plus with witnesses in n^{2.85429+o(1)}
-- statement:
--   For every positive rational delta there is a uniform deterministic word-RAM program computing the exact $(\min,+)$-product of two $n\times n$ integer matrices with a minimizing index $k_{ij}$ for every entry, for entries of absolute value at most $n^\kappa$, within $O(n^{2.85429+\delta})$ steps. This is the fixed-delta rendering of the integer part of Theorem m:main, whose rate is the single-chart listing rate $\sigma=\sigma_I=2.85429$.
-- source:
--   https://github.com/icekylinx/math-research/blob/main/preprints/min-plus-sparse-modular-listing/v1/source/main.tex, Theorem m:main (integer row of the table), Theorem m:listing (single chart)

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.MPS_minPlus :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.MinPlusProduct.SolvedInTime (2.85429 + δ) := by
  sorry

-- Corollary m:apsp, integer model.  APSP in the same rate as Theorem m:main;
-- zero loops, replace missing edges by 8nW, repeated Boolean/signed squaring.
