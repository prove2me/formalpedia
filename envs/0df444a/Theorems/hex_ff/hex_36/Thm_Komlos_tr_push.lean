-- Prove2me | Theorems.hex_ff.hex_36.Thm_Komlos_tr_push
-- name    : Komlos.tr_push
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:58.894186+00:00
-- url     : https://prove2.me/theorems/ff36b3fb-17f6-4df2-8b5a-4746823b2516
-- title:
--   Komlos: tr push
-- statement:
--   The Komlos construction uses the tr push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L57-L61
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean#L57-L61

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

theorem Komlos.tr_push (u : E) (P : E →₀ ℝ) : tr (e u) (push e he P) = push e he (tr u P) := by sorry
