-- Prove2me | Theorems.hex_f4.hex_87.Thm_GlobalTheory_ParahoricVec_act_one
-- name    : GlobalTheory.ParahoricVec.act_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:02:14.913983+00:00
-- url     : https://prove2.me/theorems/f48715a2-1a3e-4596-a852-16ebb6d276ec
-- title:
--   Parahoric Vec: act one
-- statement:
--   The Parahoric Vec construction uses the act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsBiequivariant.lean#L99-L111

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))

theorem GlobalTheory.ParahoricVec.act_one (χ : kˣ →* ℂˣ) (p : parab k (two (stdSum (rfl : r + t = r + t)))) :
    ((twist ((extTensor (detRep (Fin r) (1 : kˣ →* ℂˣ)) (detRep (Fin t) χ)).comp
        (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom) (deltaHalf k (Two (Fin r) (Fin t)))).comp
      (leviProj k (two (stdSum (rfl : r + t = r + t))))) p ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
    (leftChar r t χ p : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by sorry
