-- Prove2me | Theorems.hex_e5.hex_d5.Thm_GlobalTheory_ConeSmallMidJBInner_isLevi_mul
-- name    : GlobalTheory.ConeSmallMidJBInner.isLevi_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:39:33.02816+00:00
-- url     : https://prove2.me/theorems/e5d5b832-bf82-5cb3-9184-5732e88de4fa
-- title:
--   Cone Small Mid JBInner: is Levi mul
-- statement:
--   The Cone Small Mid JBInner construction uses the is Levi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarFirst.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarFirst.lean#L28-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_60.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviEvaluationCompatibleStatement
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegralStatement
import Definitions.hex_92.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedTripleIsotropicPlaneStatement
import Definitions.hex_73.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarThirdStatement
import Definitions.hex_5c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarFirst
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_ThKSplitEx_isLevi_mul
import Theorems.hex_73.hex_fd.Thm_GlobalTheory_UnfoldQ_isLevi_mul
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJBInner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSmallMidJBInner.isLevi_mul {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {v v' : UA σ W₁.J} {m m' : UA σ W.J}
    (h : IsLevi H' 1 v m) (h' : IsLevi H' 1 v' m') : IsLevi H' 1 (v * v') (m * m') := by sorry
