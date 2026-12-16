-- Prove2me | solution 1 for Couret.Palomar.classification
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T18:02:33.015927+00:00
-- url     : https://prove2.me/submissions/0b7c56ea-dfa9-4018-b41e-89a2602d7ec2

import Definitions.hex_2b.hex_f1.Def_Couret_Strobo2TorsCore_3589e2e5b464
set_option autoImplicit false

open Couret.STROBO2TORS in
theorem solution {G : Type*} [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (hS : S.card = 3) (hT : T.card = 3) :
    (∀ z : G, orderedSquare S z = orderedSquare T z) ↔
      OrdinaryPartner S T ∨ ExceptionalPartner S T :=
  orderedSquare_classification_iff S T hS hT
