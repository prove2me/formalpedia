-- Prove2me | Theorems.hex_e2.hex_66.Thm_Formalism_IndefR_Eqv_fatou_om
-- name    : Formalism.IndefR.Eqv.fatou_om
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:22:53.745861+00:00
-- url     : https://prove2.me/theorems/e2665fb1-ff7c-557d-9659-4e0f76092498
-- title:
--   Eqv: fatou om
-- statement:
--   The Eqv construction uses the fatou om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FatouOm.lean#L15-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/FatouOm.lean#L15-L83

import Definitions.hex_e2.hex_3c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ShiftedBound
import Definitions.hex_1b.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FatouOm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}

theorem Formalism.IndefR.Eqv.fatou_om {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hω : IsWeilDatumO ψ S T χS χT om)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) {L : (Fin k → ℝ) →+ WO S T} {P : WO S T →+ (Fin k → ℝ)}
    (hL : IsRealFrame L) (hPc : Continuous P) (hLP : ∀ w, L (P w) = eInf D • w) (g : GA D S) (h : GA D T)
    {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) {n : ℕ} (l : Fin n → Fin k) :
    ∫⁻ x in 𝓕, ‖dH ψ L l (om (g, h) f) x‖ₑ ^ 2 ∂μ ≤
      ∫⁻ x in 𝓕, ‖dH ψ ((actOAdd g⁻¹ h⁻¹).comp L) l f x‖ₑ ^ 2 ∂μ := by sorry
