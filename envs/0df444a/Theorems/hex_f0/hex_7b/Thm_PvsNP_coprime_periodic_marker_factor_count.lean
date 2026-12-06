-- Prove2me | Theorems.hex_f0.hex_7b.Thm_PvsNP_coprime_periodic_marker_factor_count
-- name    : PvsNP.coprime_periodic_marker_factor_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:38:20.889648+00:00
-- url     : https://prove2.me/theorems/f07bbf5c-3da6-54b2-a258-514d63070888
-- title:
--   Coprime periodic tracks have one window per joint phase
-- statement:
--   Two Boolean tracks mark exactly the multiples of two positive coprime periods. A library of exact paired windows of length the larger period, with a record for every start less than the product of the periods, must have at least that product many records.
-- source:
--   A full marker period identifies the phase, and the Chinese remainder theorem identifies the joint phase.

import Mathlib

theorem PvsNP.coprime_periodic_marker_factor_count {Record : Type} [Fintype Record] (p q : ℕ) (pPositive : 0 < p) (qPositive : 0 < q)
    (coprime : p.Coprime q) (record : Fin (p * q) → Record)
    (read : Record → Fin (max p q) → Bool × Bool)
    (reads : ∀ start offset, read (record start) offset =
      (decide ((start.val + offset.val) % p = 0), decide ((start.val + offset.val) % q = 0))) :
    p * q ≤ Fintype.card Record := by sorry
