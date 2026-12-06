-- Prove2me | Theorems.hex_e9.hex_66.Thm_GlobalTheory_ThKTorus_nondegenerate_colTraceBil
-- name    : GlobalTheory.ThKTorus.nondegenerate_colTraceBil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:58.562311+00:00
-- url     : https://prove2.me/theorems/e966529a-151e-5c2c-883a-96abeb3566bb
-- title:
--   Th KTorus: nondegenerate col Trace Bil
-- statement:
--   The Th KTorus construction uses the nondegenerate col Trace Bil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBasisOfUnitaryFrame.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBasisOfUnitaryFrame.lean#L83-L99

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_b5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBasisOfUnitaryFrame
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory GlobalTheory.ThKTorus
open Module
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.ThKTorus.nondegenerate_colTraceBil [CharZero F] [FiniteDimensional F E] (σ : E →ₐ[F] E) (hσ : ∀ a, σ (σ a) = a)
    {d : ℕ} {K : Matrix (Fin d) (Fin d) E} (hK : K.det ≠ 0) : (colTraceBil σ K).Nondegenerate := by sorry
