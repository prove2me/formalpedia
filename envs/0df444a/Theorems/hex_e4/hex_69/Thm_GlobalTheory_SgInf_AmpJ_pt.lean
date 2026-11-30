-- Prove2me | Theorems.hex_e4.hex_69.Thm_GlobalTheory_SgInf_AmpJ_pt
-- name    : GlobalTheory.SgInf.AmpJ.pt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:00:26.093289+00:00
-- url     : https://prove2.me/theorems/e4696a49-d7a0-5e94-9ed8-12ea31e22af1
-- title:
--   Amp J: pt
-- statement:
--   The Amp J construction uses the pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L133-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L133-L157

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}

theorem GlobalTheory.SgInf.AmpJ.pt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp]
    {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [CompleteSpace Wq]
    (σ : Mat k r → (H →L[ℂ] H)) (z z' : Fin (2 * r + k + 1) → ℂ) (c₀ : ℂ) (π : Mat k r → (Wp →L[ℂ] Wp))
    (π' : Mat k r → (Wq →L[ℂ] Wq)) (x y : H) (ξ : Wp) (ξ' : Wq)
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    (hπ : IsURepOn (UWset k r z) π) (hπ' : IsURepOn (UWset k r z') π') (γ : Mat k r)
    {h n h' n' : Mat k r} (hh : h ∈ UWset k r z) (hn : n ∈ Nset k r) (hh' : h' ∈ UWset k r z')
    (hn' : n' ∈ Nset k r) :
    coef σ x y (h * n * γ * (h' * n')⁻¹) •
        rk1 (PiS (psi k r z c₀) π (h * n)⁻¹ ξ) (PiS (psi k r z' c₀) π' (h' * n')⁻¹ ξ') =
      (psi k r z c₀ n⁻¹ * star (psi k r z' c₀ n'⁻¹)) •
        ((π h⁻¹).comp ((coef σ x y (h⁻¹⁻¹ * n⁻¹⁻¹ * γ * n'⁻¹ * h'⁻¹) • rk1 ξ ξ').comp (π' h'⁻¹⁻¹))) := by sorry
