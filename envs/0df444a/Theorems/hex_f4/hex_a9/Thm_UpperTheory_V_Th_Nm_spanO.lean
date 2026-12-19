-- Prove2me | Theorems.hex_f4.hex_a9.Thm_UpperTheory_V_Th_Nm_spanO
-- name    : UpperTheory.V.Th.Nm.spanO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:48:26.632663+00:00
-- url     : https://prove2.me/theorems/f4a95914-d709-5ab8-bcb5-1d777315070c
-- title:
--   Nm: span O
-- statement:
--   The Nm construction uses the span O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/SpanOGen.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/SpanOGen.lean#L48-L51

import Definitions.hex_28.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_CjApply
import Definitions.hex_13.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_SpanOGen
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th UpperTheory.V.Th.Nm GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.Nm.spanO :
    ∀ {l : ℕ} [Fact l.Prime] {n : ℕ} (c : Coef l) (ι : Type) (r : ι → Matrix (Fin n) (Fin n) c.O), Submodule.span (Qbar l) (Set.range fun i => (r i).map (algebraMap c.O (Qbar l))) = ⊤ → ∃ a : c.O, a ≠ 0 ∧ ∀ Z : Matrix (Fin n) (Fin n) c.O, a • Z ∈ Submodule.span c.O (Set.range r) := by sorry
