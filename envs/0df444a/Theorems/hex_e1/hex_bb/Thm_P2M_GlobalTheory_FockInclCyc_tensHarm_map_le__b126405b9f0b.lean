-- Prove2me | Theorems.hex_e1.hex_bb.Thm_P2M_GlobalTheory_FockInclCyc_tensHarm_map_le__b126405b9f0b
-- name    : P2M_GlobalTheory_FockInclCyc_tensHarm_map_le__b126405b9f0b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:16:54.82366+00:00
-- url     : https://prove2.me/theorems/e1bb2f6b-fb63-568c-96b2-0385ab9fe5dc
-- title:
--   P2 M Global Theory Fock Incl Cyc tens Harm map le  b126405b9f0b: P2 M Global Theory Fock Incl Cyc tens Harm map le  b126405b9f0b
-- statement:
--   The P2 M Global Theory Fock Incl Cyc tens Harm map le  b126405b9f0b construction uses the P2 M Global Theory Fock Incl Cyc tens Harm map le  b126405b9f0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairDescentCaseB.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairDescentCaseB.lean#L31-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBLocalZetaIdentityStatement
import Definitions.hex_52.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialDecompositionStatement
import Definitions.hex_ce.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialIntegral
import Definitions.hex_2b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialVanishingStatement
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBArchimedeanIntegralStatement
import Definitions.hex_7a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBGlobalIntegral
import Definitions.hex_2f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialsInclusionLeStatement
import Definitions.hex_73.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairDescentCaseB
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
open GlobalTheory GlobalTheory.FockInclCyc

theorem P2M_GlobalTheory_FockInclCyc_tensHarm_map_le__b126405b9f0b (halg : ∀ (P Q R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (x : ℚ),
    (harmTy P Q R S x).map (polIncl P Q r₀ s₀).toLinearMap ≤ harmTy P Q (R + 1) (S + 1) x) (F : Type) [Field F] [NumberField F] (P Q R S : ℕ) (r₀ : Fin (R + 1))
    (s₀ : Fin (S + 1)) (x : InfinitePlace F → ℚ) :
    (tensHarm F P Q R S x).map (tensIncl F P Q r₀ s₀) ≤ tensHarm F P Q (R + 1) (S + 1) x := by sorry

alias «GlobalTheory».«FockInclCyc».«tensHarm_map_le'» := P2M_GlobalTheory_FockInclCyc_tensHarm_map_le__b126405b9f0b
