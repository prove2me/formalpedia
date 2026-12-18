-- Prove2me | Theorems.hex_e9.hex_34.Thm_P2M_GlobalTheory_ThK_PlaneCo_hTens_smul_right__fef2cbf774d4
-- name    : P2M_GlobalTheory_ThK_PlaneCo_hTens_smul_right__fef2cbf774d4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:33:37.518354+00:00
-- url     : https://prove2.me/theorems/e93478f1-e9ac-5116-b023-a20f06d7f361
-- title:
--   P2 M Global Theory Th K Plane Co h Tens smul right  fef2cbf774d4: P2 M Global Theory Th K Plane Co h Tens smul right  fef2cbf774d4
-- statement:
--   The P2 M Global Theory Th K Plane Co h Tens smul right  fef2cbf774d4 construction uses the P2 M Global Theory Th K Plane Co h Tens smul right  fef2cbf774d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L24-L28

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]

theorem P2M_GlobalTheory_ThK_PlaneCo_hTens_smul_right__fef2cbf774d4 (JA : Matrix α α S) (JB : Matrix β β S) (t : S) (x y : Matrix α β S) :
    hTens c JA JB x (t • y) = c t * hTens c JA JB x y := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«hTens_smul_right'» := P2M_GlobalTheory_ThK_PlaneCo_hTens_smul_right__fef2cbf774d4
