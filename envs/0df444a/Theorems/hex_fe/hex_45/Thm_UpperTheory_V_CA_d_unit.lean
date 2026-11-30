-- Prove2me | Theorems.hex_fe.hex_45.Thm_UpperTheory_V_CA_d_unit
-- name    : UpperTheory.V.CA.d_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:18:57.654145+00:00
-- url     : https://prove2.me/theorems/fe452b0a-ec38-488a-adc8-1b2938cd76ec
-- title:
--   CA: d unit
-- statement:
--   The CA construction uses the d unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DUnit.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DUnit.lean#L8-L26

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_2f.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ChEltOne
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
import Definitions.hex_c0.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.d_unit :
    ∀ {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E), D.IsCH → (∀ x, IsUnit x ↔ IsUnit (D.val x)) ∧ Algebra.IsIntegral A E := by sorry
