-- Prove2me | Theorems.hex_f1.hex_33.Thm_P2M_UpperTheory_V_Fb_ofKZ___82ea78409710
-- name    : P2M_UpperTheory_V_Fb_ofKZ___82ea78409710
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:31:47.605295+00:00
-- url     : https://prove2.me/theorems/f133a52c-4d7d-53e1-b157-2d74c882fdf2
-- title:
--   P2 M Upper Theory V Fb of KZ   82ea78409710: P2 M Upper Theory V Fb of KZ   82ea78409710
-- statement:
--   The P2 M Upper Theory V Fb of KZ   82ea78409710 construction uses the P2 M Upper Theory V Fb of KZ   82ea78409710 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L64-L66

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

theorem P2M_UpperTheory_V_Fb_ofKZ___82ea78409710 (k : TR.Kinf E a) (ψ : smoothKZ E a) :
    ofKZ E a ((gkModule E a).σ (cptEq E a k) ψ) = TR.cptRep E a k (ofKZ E a ψ) := by sorry

alias «UpperTheory».«V».«Fb».«ofKZ_σ» := P2M_UpperTheory_V_Fb_ofKZ___82ea78409710
