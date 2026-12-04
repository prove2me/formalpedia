-- Prove2me | Theorems.hex_e2.hex_e0.Thm_GlobalTheory_SchurExt_SmoothPart_mkGL_split
-- name    : GlobalTheory.SchurExt.SmoothPart.mkGL_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:31:02.529628+00:00
-- url     : https://prove2.me/theorems/e2e074f8-e6a7-55aa-bb88-3320ef5640bb
-- title:
--   Smooth Part: mk GL split
-- statement:
--   The Smooth Part construction uses the mk GL split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L97-L109

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.SmoothPart.mkGL_split {k : ℕ} (N : Matrix (Fin k) (Fin k) (Ad E)) (h : IsUnit N.det) :
    mkGL N = infGL E k (mkGL (N.map (pInf E))) * finGL E k (mkGL (N.map (pFin E))) := by sorry
