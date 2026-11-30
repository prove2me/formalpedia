-- Prove2me | Theorems.hex_73.hex_ae.Thm_Kourovka_MetabelianEnumeration_ConeVerifier_cubeRows_iff
-- name    : Kourovka.MetabelianEnumeration.ConeVerifier.cubeRows_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T07:52:41.029723+00:00
-- url     : https://prove2.me/theorems/73ae41a3-88d4-4691-913b-0f71135d3996
-- title:
--   Cone Verifier: cube Rows iff
-- statement:
--   The Cone Verifier construction uses the cube Rows iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Polyhedral/ConeVerifier.lean#L71-L86
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Polyhedral/ConeVerifier.lean#L71-L86

import Definitions.hex_aa.hex_a1.Def_Kourovka_Polyhedral_FourierMotzkin
import Definitions.hex_f6.hex_6b.Def_Kourovka_Polyhedral_ConeVerifier
set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ConeVerifier
open FourierMotzkin

theorem Kourovka.MetabelianEnumeration.ConeVerifier.cubeRows_iff {n : ℕ} (x : Fin n → ℝ) :
    Satisfies (cubeRows n) x ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by sorry
