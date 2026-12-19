-- Prove2me | Theorems.hex_f5.hex_69.Thm_P2M_UpperTheory_V_Fb_ofKZ___6b4e50855565
-- name    : P2M_UpperTheory_V_Fb_ofKZ___6b4e50855565
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:32:01.330549+00:00
-- url     : https://prove2.me/theorems/f56904d2-f30e-546f-8120-fd6d98ba1022
-- title:
--   P2 M Upper Theory V Fb of KZ   6b4e50855565: P2 M Upper Theory V Fb of KZ   6b4e50855565
-- statement:
--   The P2 M Upper Theory V Fb of KZ   6b4e50855565 construction uses the P2 M Upper Theory V Fb of KZ   6b4e50855565 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L68-L70

import Definitions.hex_39.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_AutomorphicFormsLeSm
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem P2M_UpperTheory_V_Fb_ofKZ___6b4e50855565 (k : GL (Fin a) (Af E)) (ψ : smoothKZ E a) :
    ofKZ E a (finRepKZ E a k ψ) = TR.finRep E a k (ofKZ E a ψ) := by sorry

alias «UpperTheory».«V».«Fb».«ofKZ_τ» := P2M_UpperTheory_V_Fb_ofKZ___6b4e50855565
