-- Prove2me | Theorems.hex_fe.hex_1c.Thm_GlobalTheory_ConeA_I_smul
-- name    : GlobalTheory.ConeA.I_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:18:19.21929+00:00
-- url     : https://prove2.me/theorems/fe1c954f-1cb8-5759-b8c6-29f288c8fb4b
-- title:
--   Cone A: I smul
-- statement:
--   The Cone A construction uses the I smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleEigenFactor.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleEigenFactor.lean#L22-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCmStatement
import Definitions.hex_01.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroThetaPureTensorStatement
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactStatement
import Definitions.hex_3f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleSeesawConfigurationStatement
import Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferAlongConfigAThirdStatement
import Definitions.hex_d5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactor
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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeA.I_smul {a a' : ℕ} {G : Geo σ a a'} (om : Rep σ G.V G.W) (c : ℂ) (Ψ : (Fin a × Fin (a + a') → AF F) → ℂ)
    (h : UA σ G.W.J) : G.M.I om (c • Ψ) h = c * G.M.I om Ψ h := by sorry
