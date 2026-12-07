-- Prove2me | Theorems.hex_e9.hex_bc.Thm_GlobalTheory_XiArchDecay_size_le
-- name    : GlobalTheory.XiArchDecay.size_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:38:01.690479+00:00
-- url     : https://prove2.me/theorems/e9bcc254-d456-59ff-8db0-1802e56bf7ac
-- title:
--   Xi Arch Decay: size le
-- statement:
--   The Xi Arch Decay construction uses the size le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsAdaptedPlaneEigenMap.lean#L85-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelsAdaptedPlaneEigenMap.lean#L85-L105

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAdaptedPlaneEigenMap
import Theorems.hex_7a.hex_2a.Thm_Formalism_L2_Indef_Tree_size_le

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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XiArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.XiArchDecay.size_le {n m : ℕ} (b : Module.Basis (Fin m) F E) : ∃ c : ℝ, 1 ≤ c ∧ ∀ ξ : Fin n → E,
    1 + ∑ i, ∑ w : InfinitePlace E, w (ξ i) ≤
      c * (1 + ‖fun p : Fin n × Fin m => mixedEmbedding F (b.repr (ξ p.1) p.2)‖) := by sorry
