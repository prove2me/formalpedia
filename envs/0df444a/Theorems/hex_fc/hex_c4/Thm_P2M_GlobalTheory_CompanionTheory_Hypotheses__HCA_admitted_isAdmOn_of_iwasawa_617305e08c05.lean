-- Prove2me | Theorems.hex_fc.hex_c4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_isAdmOn_of_iwasawa_617305e08c05
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_isAdmOn_of_iwasawa_617305e08c05
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:03.712998+00:00
-- url     : https://prove2.me/theorems/fcc4886f-d39f-5482-9e3d-65d8b1b60766
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA admitted is Adm On of iwasawa 617305e08c05: P2 M Global Theory Companion Theory Hypotheses  HCA admitted is Adm On of iwasawa 617305e08c05
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA admitted is Adm On of iwasawa 617305e08c05 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA admitted is Adm On of iwasawa 617305e08c05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L184-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L184-L227

import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_9c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SecondCountableGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open MeasureTheory CompanionTheory.D.gk.admitted
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.admitted
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_isAdmOn_of_iwasawa_617305e08c05 {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hI : ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ g ∈ G, ∃ k ∈ maxCpt G, ∃ s ∈ G, g = k * s ∧ (Uᴴ * s * U).BlockTriangular id)
    (hU : IsURepOn G π) (hirr : IsIrredOn G π) : IsAdmOn G π := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«admitted».«isAdmOn_of_iwasawa» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_isAdmOn_of_iwasawa_617305e08c05
