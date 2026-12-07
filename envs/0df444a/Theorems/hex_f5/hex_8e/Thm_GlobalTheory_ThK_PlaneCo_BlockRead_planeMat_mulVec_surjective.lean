-- Prove2me | Theorems.hex_f5.hex_8e.Thm_GlobalTheory_ThK_PlaneCo_BlockRead_planeMat_mulVec_surjective
-- name    : GlobalTheory.ThK.PlaneCo.BlockRead.planeMat_mulVec_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:11:55.631158+00:00
-- url     : https://prove2.me/theorems/f58e5971-f25e-5e8e-bea5-445573455550
-- title:
--   Block Read: plane Mat mul Vec surjective
-- statement:
--   The Block Read construction uses the plane Mat mul Vec surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRestriction.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRestriction.lean#L13-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.BlockRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneCo.BlockRead.planeMat_mulVec_surjective {σ : E →ₐ[F] E} {B : Base F E} {n n₁ i₀ i₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁}
    {H : Plane E n n₁} (hL : Y.L.IsLattice E) (hA : H.IsAdapted σ B Y Y₁ i₀ i₁) :
    Function.Surjective (planeMat H).mulVec := by sorry
