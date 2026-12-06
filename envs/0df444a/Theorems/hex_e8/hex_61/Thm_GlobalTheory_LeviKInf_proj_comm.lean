-- Prove2me | Theorems.hex_e8.hex_61.Thm_GlobalTheory_LeviKInf_proj_comm
-- name    : GlobalTheory.LeviKInf.proj_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:09:01.885656+00:00
-- url     : https://prove2.me/theorems/e8610e8f-d56a-59f8-84db-1db52c18c9bb
-- title:
--   Levi KInf: proj comm
-- statement:
--   The Levi KInf construction uses the proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteCompactLeviLift.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfiniteCompactLeviLift.lean#L73-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCm
import Definitions.hex_23.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompIsotropicVector
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_RealIwasawa_proj_comm
import Theorems.hex_8c.hex_2d.Thm_GlobalTheory_RealWeil_Osc_proj_comm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviKInf
open Matrix

theorem GlobalTheory.LeviKInf.proj_comm {d d₁ : ℕ} (θ : Matrix (Fin d) (Fin d) ℂ) (θ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ι : Matrix (Fin d) (Fin d₁) ℂ) (π : Matrix (Fin d₁) (Fin d) ℂ) (x y r r' : Fin d → ℂ) (c : ℂ)
    (hid : Matrix.of (fun i j => x i * r j) + ι * π - Matrix.of (fun i j => y i * r' j) = 1)
    (hθθ : θ * θ = 1) (hθι : θ * ι = ι * θ₁) (hc : c ≠ 0) (hy : y = c • θ *ᵥ x) (hπι : π * ι = 1)
    (hπx : π *ᵥ x = 0) (hπy : π *ᵥ y = 0) : π * θ = θ₁ * π := by sorry
