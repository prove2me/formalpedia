-- Prove2me | Theorems.hex_ed.hex_19.Thm_NRR_NiceMV_not_zero_right
-- name    : NRR.NiceMV.not_zero_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:31.541424+00:00
-- url     : https://prove2.me/theorems/ed19d819-3838-5e04-8f9e-928a769e1055
-- title:
--   Nice MV: not zero right
-- statement:
--   The Nice MV construction uses the not zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L86-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/ZeroSet.lean#L86-L89

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV

theorem NRR.NiceMV.not_zero_right
    (φ : NiceMV X) (x : X) :
    ¬ φ.Zero x SignedInterval.right := by sorry
