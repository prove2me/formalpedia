-- Prove2me | Theorems.hex_f0.hex_38.Thm_GlobalTheory_IsoPhaseNonzero_form_mulVec
-- name    : GlobalTheory.IsoPhaseNonzero.form_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:36.290653+00:00
-- url     : https://prove2.me/theorems/f0385765-2bf7-5744-bcb3-55788fbe7bd2
-- title:
--   Iso Phase Nonzero: form mul Vec
-- statement:
--   The Iso Phase Nonzero construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseNontrivialCharacter.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseNontrivialCharacter.lean#L111-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_e7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOne
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseNontrivialCharacter
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IsoPhaseNonzero
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IsoPhaseNonzero.form_mulVec {n n₁ : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E)
    (w u : Fin n₁ → E) : form σ J (ι *ᵥ w) (ι *ᵥ u) = form σ (ιᵀ * J * ι.map σ) w u := by sorry
