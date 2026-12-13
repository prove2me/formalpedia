-- Prove2me | Theorems.hex_ef.hex_8a.Thm_MindUploadOpen_CirculantNeuralEndomorphisms_remainder_one_count
-- name    : MindUploadOpen.CirculantNeuralEndomorphisms.remainder_one_count
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:17:37.437637+00:00
-- url     : https://prove2.me/theorems/ef8a3cb3-0363-5f13-be7d-eeb934cdd600
-- title:
--   Known result 5.23: circulant codes with remainder 1
-- statement:
--   For natural numbers n, p, d satisfying 2<p<n-1, with p and n coprime and n=pd+1, the number of neural-ring endomorphisms of the circulant code is 3n.
-- source:
--   Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Proposition 5.23. This is a known result, including the source coprimality hypothesis.

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

theorem MindUploadOpen.CirculantNeuralEndomorphisms.remainder_one_count
    (n p d : ℕ) (hp : 2 < p) (hpn : p < n - 1)
    (hcoprime : Nat.Coprime p n) (hn : n = p * d + 1) :
    endomorphismCount n p = 3 * n := by
  sorry
