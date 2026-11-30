-- Prove2me | Theorems.hex_eb.hex_51.Thm_MohP3_Gen_f2f4_mem_Q
-- name    : MohP3.Gen.f2f4_mem_Q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:49:28.704248+00:00
-- url     : https://prove2.me/theorems/eb5117cf-9b74-43e1-91ae-7bf07b863cff
-- title:
--   Gen: f2f4 mem Q
-- statement:
--   The Gen construction uses the f2f4 mem Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Generic.lean#L239-L243
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Generic.lean#L239-L243

module
public import Mathlib
public import Definitions.hex_f4.hex_08.Def_MohP3_Generic
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MohP3 MohP3.Gen
variable {A : Type*} [CommRing A]
variable (x y z : A)
variable [Algebra ℚ A]

theorem MohP3.Gen.f2f4_mem_Q : f2 x y z * f4 x y z ∈ Q x y z := by sorry
