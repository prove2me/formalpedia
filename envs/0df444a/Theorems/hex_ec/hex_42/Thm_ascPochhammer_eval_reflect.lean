-- Prove2me | Theorems.hex_ec.hex_42.Thm_ascPochhammer_eval_reflect
-- name    : ascPochhammer_eval_reflect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:31.802458+00:00
-- url     : https://prove2.me/theorems/ec42c0af-20f3-495b-8ccd-dc266bf34637
-- title:
--   asc Pochhammer eval reflect: asc Pochhammer eval reflect
-- statement:
--   Reflection of ascending Pochhammer symbols, including their zeros.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L74-L80
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L74-L80

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section

theorem ascPochhammer_eval_reflect {R : Type*} [CommRing R] (p : R) (n : ℕ) :
    (ascPochhammer R n).eval (1 - p - n) =
      (-1 : R) ^ n * (ascPochhammer R n).eval p := by sorry
