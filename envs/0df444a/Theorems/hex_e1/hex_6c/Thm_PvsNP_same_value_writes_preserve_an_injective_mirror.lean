-- Prove2me | Theorems.hex_e1.hex_6c.Thm_PvsNP_same_value_writes_preserve_an_injective_mirror
-- name    : PvsNP.same_value_writes_preserve_an_injective_mirror
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:43.347717+00:00
-- url     : https://prove2.me/theorems/e16c4e5f-ed4b-54cb-8dbf-607c5f102533
-- title:
--   Paired writes preserve mirror agreement without recovering values
-- statement:
--   Two stores are related by an injective mirror map on addresses. A write replaces the cells of a mirrored pair with the same value. After any sequence of such writes, the two stores agree at every written pair and at every pair that already agreed initially.
-- source:
--   Inductive relational assertion for mirrored copying at distinct addresses.

import Mathlib

theorem PvsNP.same_value_writes_preserve_an_injective_mirror {Left Right Value : Type} [DecidableEq Left] [DecidableEq Right]
    (mirror : Left → Right) (inj : Function.Injective mirror)
    (mem : (Left → Value) × (Right → Value)) (writes : List (Left × Value)) (a : Left)
    (known : a ∈ writes.map Prod.fst ∨ mem.1 a = mem.2 (mirror a)) :
    let update := fun (s : (Left → Value) × (Right → Value)) (request : Left × Value) =>
      (Function.update s.1 request.1 request.2,
        Function.update s.2 (mirror request.1) request.2)
    (writes.foldl update mem).1 a = (writes.foldl update mem).2 (mirror a) := by sorry
