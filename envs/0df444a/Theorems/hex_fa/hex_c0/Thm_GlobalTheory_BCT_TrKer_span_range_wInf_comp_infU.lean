-- Prove2me | Theorems.hex_fa.hex_c0.Thm_GlobalTheory_BCT_TrKer_span_range_wInf_comp_infU
-- name    : GlobalTheory.BCT.TrKer.span_range_wInf_comp_infU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:18:57.675706+00:00
-- url     : https://prove2.me/theorems/fac0f38a-0e7f-524a-b428-f3d0ff1f4cd3
-- title:
--   Tr Ker: span range w Inf comp inf U
-- statement:
--   The Tr Ker construction uses the span range w Inf comp inf U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRealPointsWeightRepresentationEqTop.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRealPointsWeightRepresentationEqTop.lean#L12-L16

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_20.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicMapPhiInjective
import Definitions.hex_a5.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRealPointsWeightRepresentationEqTop
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer

theorem GlobalTheory.BCT.TrKer.span_range_wInf_comp_infU : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (lam : InfinitePlace E → DomWeight n),
    Submodule.span ℂ (Set.range ((wInf lam).comp (infU E n).subtype)) = ⊤ := by sorry
