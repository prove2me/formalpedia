-- Prove2me | Theorems.hex_f2.hex_af.Thm_GlobalTheory_LeviModulus_HCoord_incM_map_cA
-- name    : GlobalTheory.LeviModulus.HCoord.incM_map_cA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:10:44.890024+00:00
-- url     : https://prove2.me/theorems/f2af82f5-86dd-5e4b-b027-8745884d66b3
-- title:
--   HCoord: inc M map c A
-- statement:
--   The HCoord construction uses the inc M map c A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHomeomorphHeisenberg.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHomeomorphHeisenberg.lean#L41-L43

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenberg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass GlobalTheory.LeviModulus.HCoord
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviModulus.HCoord.incM_map_cA (σ : E →ₐ[F] E) {m k : ℕ} (A : Matrix (Fin m) (Fin k) E) :
    (incM F A).map (cA σ) = incM F (A.map σ) := by sorry
