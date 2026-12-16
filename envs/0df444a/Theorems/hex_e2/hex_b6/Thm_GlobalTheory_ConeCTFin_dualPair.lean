-- Prove2me | Theorems.hex_e2.hex_b6.Thm_GlobalTheory_ConeCTFin_dualPair
-- name    : GlobalTheory.ConeCTFin.dualPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:46:24.205918+00:00
-- url     : https://prove2.me/theorems/e2b6cd27-5936-546e-921f-1f1b49525bbe
-- title:
--   Cone CTFin: dual Pair
-- statement:
--   The Cone CTFin construction uses the dual Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBHaarMeasureUnfolding.lean#L78-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBHaarMeasureUnfolding.lean#L78-L97

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_6c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExists
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegralStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyBoundedUniformlyStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBCompactSupportStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_4d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBSecond
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoundedHeightReduction
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBHaarMeasureUnfolding
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_ArchDualPair_dualPair
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeCTFin
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.HeisSchA GlobalTheory.XTermDecay

theorem GlobalTheory.ConeCTFin.dualPair {n d : ℕ} (J : Matrix (Fin n) (Fin n) E) (J' : Matrix (Fin d) (Fin d) E) (x y : Fin n → E) (x' y' : Fin d → E)
    (h1 : form σ J y x = 1) (h2 : form σ J' x' y' = 1) : ∃ t : Fin (Module.finrank F E) → E, ∀ i j,
      symp (R := AF F) (cA σ) (-1) (incM F J) (incM F J')
        (inclR (F := F) (AF F) (σ (Module.finBasis F E j)) • Matrix.vecMulVec (incV F y) (incV F x'))
        (inclR (F := F) (AF F) (t i) • Matrix.vecMulVec (incV F x) (incV F y')) = if i = j then 1 else 0 := by sorry
