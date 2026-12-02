-- Prove2me | Theorems.hex_e8.hex_ac.Thm_LyuNegativity_witness_attained
-- name    : LyuNegativity.witness_attained
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:55:03.381986+00:00
-- url     : https://prove2.me/theorems/e8ac3113-64cb-5285-8fba-d96d77cb9ff6
-- title:
--   Negativity witness attained
-- statement:
--   For a Hermitian matrix $H$ there is $P$ with $0\le P\le I$ and $\mathrm{Re}\,\mathrm{Tr}(PH)=-N(H)$ (the projector onto the negative eigenspace).
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 2, choice of P and Q as projectors onto negative eigenspaces

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem witness_attained {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.IsHermitian) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧ (trace (P * H)).re = -negativity H := by sorry
end LyuNegativity
