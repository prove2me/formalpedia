-- Prove2me | Theorems.hex_f1.hex_18.Thm_ConantFreitagMubayiTerry2026_order_bound_embedding
-- name    : ConantFreitagMubayiTerry2026.order_bound_embedding
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:31:07.165874+00:00
-- url     : https://prove2.me/theorems/f11844c5-9a72-52a1-b395-ea638a684067
-- title:
--   Corollary 3.3: order at most 2^(3^(n^2-1))
-- statement:
--   A finite partial plane with n >= 2 points embeds in the affine plane of a finite presemifield of order at most 2^(3^(n^2-1)).
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 3, Corollary cor:orderbound

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem order_bound_embedding {P : Type} [Finite P] (L : Set (Set P)) (hL : IsPartialPlane L)
    (hn : 2 ≤ Nat.card P) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (mul : F → F → F),
      IsPresemifieldMul mul ∧ Fintype.card F ≤ 2 ^ (3 ^ (Nat.card P ^ 2 - 1)) ∧
      Embeds L (affineLines F mul) := by sorry

end ConantFreitagMubayiTerry2026
