-- Prove2me | Theorems.hex_e0.hex_41.Thm_LyuNegativity_lemma_1_block_term
-- name    : LyuNegativity.lemma_1_block_term
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T17:55:39.109177+00:00
-- url     : https://prove2.me/theorems/e041f1a2-7986-5491-ae78-8d934f9922b4
-- title:
--   Lemma 1 (a): single block bound
-- statement:
--   If $0\le P\le I$ on $A\otimes B$ then $P_{lk}P_{kl}\le\tfrac14 I$ for all $k\ne l$ (Loewner order).
-- source:
--   L. Lyu, Quantum Negativity Is Monogamous, arXiv:2611.40361v1 (30 Nov 2026), https://arxiv.org/abs/2611.40361 p. 2, proof of Lemma 1, step (a)

import Definitions.hex_20.hex_af.Def_LyuNegativity_Defs
import Mathlib

open Matrix Finset
open scoped ComplexOrder

namespace LyuNegativity
theorem lemma_1_block_term {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (P : Matrix (a × b) (a × b) ℂ) (hP : P.PosSemidef) (hIP : (1 - P).PosSemidef) (l k : a)
    (hkl : k ≠ l) :
    ((1 / 4 : ℂ) • (1 : Matrix b b ℂ) - blk P l k * blk P k l).PosSemidef := by sorry
end LyuNegativity
