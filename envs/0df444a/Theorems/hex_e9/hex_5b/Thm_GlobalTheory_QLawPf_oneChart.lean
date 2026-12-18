-- Prove2me | Theorems.hex_e9.hex_5b.Thm_GlobalTheory_QLawPf_oneChart
-- name    : GlobalTheory.QLawPf.oneChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:58:07.376843+00:00
-- url     : https://prove2.me/theorems/e95b2fd6-2d40-523c-9a7e-28ea0aaaaf0d
-- title:
--   QLaw Pf: one Chart
-- statement:
--   The QLaw Pf construction uses the one Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawAtTwistOfFactorisation.lean#L229-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegralLawAtTwistOfFactorisation.lean#L229-L306

import Mathlib
import Definitions.hex_cd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIteratedQuotientIntegralFinsetSum
import Definitions.hex_5e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralIndicatorGivesLocalVacuumSplitPlaceStatement
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_be.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepAdelicIntegralFiniteTwistPlacesStatement
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegralLawAtTwistOfFactorisation
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Vac Moves InK Lat Pl latV idAt idOff intAt grpAt grpOff MxAt hand0 SplitPt extS extT)
noncomputable section
open GlobalTheory GlobalTheory.QLawPf
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
variable {t : Tup c} {j σ : ℕ} {h : j + 2 * (σ + 1) + 2 = D.R.m} {χz : (AE D)ˣ →* Circle}
set_option maxHeartbeats 1000000

theorem GlobalTheory.QLawPf.oneChart (hc : c.Is) (hv : v.Is) (hW : WeilOK (t := t) v) {w : VTup t} (F : QFam v t) (hF : F.Pins w)
    (H : Chars t F.χ j σ h χz) {ρ₁ μ₁ ρ₂ μ₂}
    (hN₁ : IsNormAt (c.V (j + 1)) (jacGrp (c.jac j (σ + 1) h).d) (v.N (j + 1)) (· ∈ w.Q) ρ₁ μ₁)
    (hN₂ : IsNormAt (c.V (j + 1 + 1)) (besGrp (c.bes (j + 1 + 1) σ (idx_step h)).d (c.bes (j + 1 + 1) σ (idx_step h)).o)
      (v.N (j + 1 + 1)) (· ∈ w.Q) ρ₂ μ₂) {Ψ₁ Ψ₂} (hΨ₁ : Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· ∈ w.Q) Ψ₁)
    (hΨ₂ : Vac c.ψ _ _ (v.N (j + 1)) (v.N (j + 1 + 1)) (· ∈ w.Q) Ψ₂) (α : t.Ch j) {φ : GA D (c.X j) → ℂ} (hφ : IsContAut _ φ)
    {f} (hf : IsContAut _ f) (hfY : f ∈ w.FY (j + 1 + 1)) :
    Iter2 ρ₁ μ₁ ρ₂ μ₂
      (fun q₁ q₂ => ∑ g ∈ (w.ε j α).support, w.ε j α g * (c.B (j + 1 + 1) σ (idx_step h)).per c.ψ
        (Chain.hand (t.sBF j (σ + 1) h) (t.sFB j σ h) (c.lnk j σ h) (c.vL j σ h) (comb c.ψ _ _ (w.eQ j) Ψ₁)
          (comb c.ψ _ _ (w.eQ (j + 1)) Ψ₂) φ g q₁.1 q₂.1) (rTrans q₂.1 f))
      (w.cQ j * ∑ γ, ∑ β, (c.B (j + 1 + 1) σ (idx_step h)).per c.ψ
        (c.bl j (t.kom j) (t.kom (j + 1)) φ (biComb c.ψ _ _ _ (w.dQ j α γ) (w.dQ (j + 1) γ β)
          (c.ctr j σ h (t.sBF j (σ + 1) h) (t.sFB j σ h) Ψ₁ Ψ₂))) (trc (w.ε (j + 1 + 1) β) f)) := by sorry
