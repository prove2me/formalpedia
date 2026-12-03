-- Prove2me | Theorems.hex_fe.hex_e4.Thm_P2M_RH_CompanionTheory_D_gk_HC_eq_zero_of_perp_A_3990cd93d4105b03
-- name    : P2M_RH_CompanionTheory_D_gk_HC_eq_zero_of_perp_A_3990cd93d4105b03
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:31:55.598915+00:00
-- url     : https://prove2.me/theorems/fee4e14c-6c17-5e0f-b94f-1f6ff8fb345d
-- title:
--   P2 M RH Companion Theory D gk HC eq zero of perp A 3990cd93d4105b03: P2 M RH Companion Theory D gk HC eq zero of perp A 3990cd93d4105b03
-- statement:
--   The P2 M RH Companion Theory D gk HC eq zero of perp A 3990cd93d4105b03 construction uses the P2 M RH Companion Theory D gk HC eq zero of perp A 3990cd93d4105b03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/GelfandCentralHolds.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/SmoothVectors/SobolevApproximation/GelfandCentralHolds.lean#L62-L75

import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_94.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CasScalar
import Definitions.hex_69.hex_5a.Def_CompanionTheory_AutomorphicTheory_HarishChandraMultiplicity_HCMult
import Definitions.hex_5b.hex_6d.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_GelfandCentralHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_RH_CompanionTheory_D_gk_HC_eq_zero_of_perp_A_3990cd93d4105b03 [CompleteSpace H] (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) {w : H}
    (hw : w ∈ smD ε σ) (h : ∀ a : H, Formalism.MainNotions.S.IsKFin ε σ a → ⟪a, w⟫_ℂ = 0) : w = 0 := by sorry

alias «CompanionTheory».«D».«gk».«HC».«eq_zero_of_perp_A» := P2M_RH_CompanionTheory_D_gk_HC_eq_zero_of_perp_A_3990cd93d4105b03
