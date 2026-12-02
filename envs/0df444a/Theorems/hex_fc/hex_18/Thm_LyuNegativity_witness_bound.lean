-- Prove2me | Theorems.hex_fc.hex_18.Thm_LyuNegativity_witness_bound
-- name    : LyuNegativity.witness_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:54:52.164004+00:00
-- url     : https://prove2.me/theorems/fc18eb9d-702e-5208-a676-c0cc903c787a
-- title:
--   Negativity witness bound
-- statement:
--   For a Hermitian matrix $H$ and any $P$ with $0\le P\le I$: $\ \mathrm{Re}\,\mathrm{Tr}(PH)\ge-N(H)$, where $N(H)$ is the sum of the absolute values of the negative eigenvalues of $H$.
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 2, witness form (used in Eq. (2) and the choice of P, Q)

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem witness_bound {n : Type*} [Fintype n] [DecidableEq n] (H P : Matrix n n ℂ)
    (hH : H.IsHermitian) (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) :
    -negativity H ≤ (trace (P * H)).re := by sorry
end LyuNegativity
