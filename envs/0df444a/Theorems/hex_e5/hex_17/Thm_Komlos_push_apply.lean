-- Prove2me | Theorems.hex_e5.hex_17.Thm_Komlos_push_apply
-- name    : Komlos.push_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:52:19.478887+00:00
-- url     : https://prove2.me/theorems/e517a520-77a1-4f7d-900e-ba3644c2bb74
-- title:
--   Komlos: push apply
-- statement:
--   The Komlos construction uses the push apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L32-L33
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L32-L33

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}

theorem Komlos.push_apply (P : E →₀ ℝ) (x : E) : push e he P (e x) = P x := by sorry
