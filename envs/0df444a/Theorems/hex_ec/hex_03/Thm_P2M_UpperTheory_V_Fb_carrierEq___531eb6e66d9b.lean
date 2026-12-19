-- Prove2me | Theorems.hex_ec.hex_03.Thm_P2M_UpperTheory_V_Fb_carrierEq___531eb6e66d9b
-- name    : P2M_UpperTheory_V_Fb_carrierEq___531eb6e66d9b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:31:46.094282+00:00
-- url     : https://prove2.me/theorems/ec0315e8-05b5-5237-b9b2-4b546c8b13c7
-- title:
--   P2 M Upper Theory V Fb carrier Eq   531eb6e66d9b: P2 M Upper Theory V Fb carrier Eq   531eb6e66d9b
-- statement:
--   The P2 M Upper Theory V Fb carrier Eq   531eb6e66d9b construction uses the P2 M Upper Theory V Fb carrier Eq   531eb6e66d9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L160-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FoundBridge.lean#L160-L161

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

theorem P2M_UpperTheory_V_Fb_carrierEq___531eb6e66d9b (π : TR.CuspSub E a) (X : TR.Lie E a) (ψ : carrier π) :
    carrierEq π ((toModule π).gk.ρ (lieEq E a X) ψ) = π.op (.lie X) (carrierEq π ψ) := by sorry

alias «UpperTheory».«V».«Fb».«carrierEq_ρ» := P2M_UpperTheory_V_Fb_carrierEq___531eb6e66d9b
