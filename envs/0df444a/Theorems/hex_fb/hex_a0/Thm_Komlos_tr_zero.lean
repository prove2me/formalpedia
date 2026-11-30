-- Prove2me | Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
-- name    : Komlos.tr_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:37:43.030373+00:00
-- url     : https://prove2.me/theorems/fba097b4-ae19-4d2b-bb76-f6ff7e6859f2
-- title:
--   Komlos: tr zero
-- statement:
--   The Komlos construction uses the tr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean#L39-L41
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean#L39-L41

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]

theorem Komlos.tr_zero (P : E →₀ ℝ) : tr 0 P = P := by sorry
