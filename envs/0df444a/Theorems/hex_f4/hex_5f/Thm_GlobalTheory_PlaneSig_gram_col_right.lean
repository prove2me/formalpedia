-- Prove2me | Theorems.hex_f4.hex_5f.Thm_GlobalTheory_PlaneSig_gram_col_right
-- name    : GlobalTheory.PlaneSig.gram_col_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:33:19.807991+00:00
-- url     : https://prove2.me/theorems/f45ff9db-78a1-58b5-ae63-d668ce934179
-- title:
--   Plane Sig: gram col right
-- statement:
--   The Plane Sig construction uses the gram col right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHermitianSignatureComplementHyperbolicPlane.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHermitianSignatureComplementHyperbolicPlane.lean#L47-L51

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleExistsSignatureRankSumLt
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.PlaneSig
open Matrix

theorem GlobalTheory.PlaneSig.gram_col_right {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ι : Matrix (Fin n) (Fin m) ℂ) (x : Fin n → ℂ) :
    ιᵀ * M * (colM x).map star = Matrix.of fun j _ => (ιᵀ *ᵥ (M *ᵥ star x)) j := by sorry
