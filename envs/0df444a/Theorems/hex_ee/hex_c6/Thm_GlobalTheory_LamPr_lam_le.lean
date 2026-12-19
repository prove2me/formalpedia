-- Prove2me | Theorems.hex_ee.hex_c6.Thm_GlobalTheory_LamPr_lam_le
-- name    : GlobalTheory.LamPr.lam_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:35:03.087067+00:00
-- url     : https://prove2.me/theorems/eec66d84-1749-5d34-b7e5-3c132603d7f9
-- title:
--   Lam Pr: lam le
-- statement:
--   The Lam Pr construction uses the lam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRestrict.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRestrict.lean#L44-L50

import Mathlib
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_53.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKillsFplusDiscreteFormStatement
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFunctionalOddWeightOddPrimeStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCongStatement
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearLimitOfCompatibleFamilyStatement
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSpanEigenOfBaseChangeEigenStatement
import Definitions.hex_31.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineFunctionalEqPeriodMulStatement
import Definitions.hex_84.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZero
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRestrict
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_9e.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lam_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LamPr
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LamPr.lam_le {lam : (ℕ → Qbar l) →ₗ[Qbar l] Qbar l} {C : ℝ} (hC : ∀ f : ℕ → Qbar l, (∀ s, ‖f s‖ ≤ 1) → ‖lam f‖ ≤ C)
    {a : Qbar l} (ha : a ≠ 0) (f : ℕ → Qbar l) (hf : ∀ s, ‖f s‖ ≤ ‖a‖) : ‖lam f‖ ≤ C * ‖a‖ := by sorry
