-- Prove2me | Theorems.hex_ea.hex_bf.Thm_GlobalTheory_T_haar_skew_scaling_idele
-- name    : GlobalTheory.T.haar_skew_scaling_idele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:31.116229+00:00
-- url     : https://prove2.me/theorems/eabfed13-eb37-5372-9220-f622058de8c2
-- title:
--   T: haar skew scaling idele
-- statement:
--   The T construction uses the haar skew scaling idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarSkewScalingIdeleStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarSkewScalingIdeleStatement.lean#L11-L15

import Mathlib
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdele
import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarSkewScalingIdeleStatement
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_skew_scaling_idele : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (hσ : ∀ e, σ (σ e) = e) (v : Pl F) (t : (AE F E)ˣ), t ∈ idelesAt E (evFin F v) →
    ∀ ν : Measure (skewAt σ (evFin F v)), ν.IsAddHaarMeasure →
      ν.map (normSmul hσ (t⁻¹ : (AE F E)ˣ).1) = absE F E t • ν := by sorry
