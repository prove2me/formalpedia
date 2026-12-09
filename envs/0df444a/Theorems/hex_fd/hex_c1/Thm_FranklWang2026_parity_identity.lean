-- Prove2me | Theorems.hex_fd.hex_c1.Thm_FranklWang2026_parity_identity
-- name    : FranklWang2026.parity_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:54:30.626593+00:00
-- url     : https://prove2.me/theorems/fdc1b7c4-9b46-5c06-a75a-3c20074ed482
-- title:
--   Identity (3.2): the alternating sum of k-th powers of Fourier coefficients vanishes
-- statement:
--   If F is k-wise union (k >= 1) then sum over S of (-1)^|S| f^(S)^k = 0.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Identity (3.2)

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem parity_identity {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (k : ℕ) (hk : 1 ≤ k)
    (h : IsRUnion k F) :
    ∑ S : Finset α, (-1 : ℝ) ^ S.card * fourier F S ^ k = 0 := by sorry

end FranklWang2026
