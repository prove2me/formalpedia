-- Prove2me | Theorems.hex_fd.hex_66.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_weilB_eq
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.weilB_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:00.530778+00:00
-- url     : https://prove2.me/theorems/fd66a486-472f-5a17-a585-096fc6e20246
-- title:
--   Cayley Transform Darboux: weil B eq
-- statement:
--   The Cayley Transform Darboux construction uses the weil B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/DarbouxExt.lean#L102-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/DarbouxExt.lean#L102-L157

import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_b6.hex_47.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_DarbouxExt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Matrix
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.weilB_eq {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {ψ : AddChar (AF F) ℂ}
    (hψ : IsStd ψ) {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
    {χ χ' : Chr F E} {om om' : UG (cA σ) JB →* Module.End ℂ ((κ → AF F) → ℂ)}
    (h : IsUWeilB (cA σ) (adeleClass F) ψ (-1) JA JB d χ om) (h' : IsUWeilB (cA σ) (adeleClass F) ψ (-1) JA JB d χ' om')
    (g : UG (cA σ) JB) (a : AE F E) (a2 : a + a = 1) (ac : cA σ a = a) (t : GL β (AE F E))
    (ht : (t : Matrix β β (AE F E)) = a • (((g : GL β (AE F E)) : Matrix β β (AE F E)) + 1))
    (hχ : χ (GeneralLinearGroup.det t) = χ' (GeneralLinearGroup.det t)) : ∀ Φ ∈ schA F κ, om g Φ = om' g Φ := by sorry
