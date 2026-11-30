-- Prove2me | Theorems.hex_eb.hex_6a.Thm_Spinor_positiveChiral_sup_negativeChiral
-- name    : Spinor.positiveChiral_sup_negativeChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:19:48.329917+00:00
-- url     : https://prove2.me/theorems/eb6a9f76-d4e2-503b-a957-d20decb59818
-- title:
--   Spinor: positive Chiral sup negative Chiral
-- statement:
--   The Spinor construction uses the positive Chiral sup negative Chiral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L103-L105
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Chiral.lean#L103-L105

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.positiveChiral_sup_negativeChiral :
    positiveChiral (R := R) (M := M) Q ⊔ negativeChiral (R := R) (M := M) Q = ⊤ := by sorry
