-- Prove2me | Theorems.hex_fb.hex_4a.Thm_GlobalTheory_bp_forms_of_thmBpDS
-- name    : GlobalTheory.bp_forms_of_thmBpDS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:54:57.698084+00:00
-- url     : https://prove2.me/theorems/fb4adb9f-2255-5390-9506-6fc505e5e2da
-- title:
--   Global Theory: bp forms of thm Bp DS
-- statement:
--   The Global Theory construction uses the bp forms of thm Bp DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BpFormsOfThmBpDS.lean#L124-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BpFormsOfThmBpDS.lean#L124-L168

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenGapCoefStatement
import Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLocalSectionBoundsStatement
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBesselScaleBoundStatement
import Definitions.hex_4e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpqRepVocabularyAgree
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BpFormsOfThmBpDS
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants GlobalTheory.ThA
open GlobalTheory

theorem GlobalTheory.bp_forms_of_thmBpDS : BranchingSupport.Hyps → ThmBpDS → ∀ Ch : ℝ, ∃ Cb Cg₀ : ℝ, ∀ Cg : ℝ, Cg₀ ≤ Cg → (∀ (D : D7) (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (f : B.Mat D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b : ℝ), LocOk D Ch Cg L lam0 ka b 1 → AllGaps lam0 (200 * l1 L.lam lam0) → IsKFinCoefH L.σ f → IsSection D.R.k D.R.rS L.z L.z' μsec → ∀ γ : Point ℂ (D.R.rS + 1), Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0 → BpIneq D Cb L f μsec b γ) ∧ (∀ D : D7, Formalism.MainNotions.OnePlaceEstimates.TheoremBPrimePointwise D Ch Cg Cb) ∧ ∀ (D : D7) (Cu Cg' : ℝ), 200 * Cu ≤ Cg' → Formalism.MainNotions.OnePlaceEstimates.UniformityTheoremBPrime D Ch Cu Cg Cg' Cb := by sorry
