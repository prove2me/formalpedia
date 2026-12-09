-- Prove2me | Theorems.hex_f2.hex_73.Thm_GlobalTheory_SphEis_adelicMatrixOfTensor_gram_conjTranspose_mul
-- name    : GlobalTheory.SphEis.adelicMatrixOfTensor_gram_conjTranspose_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:47:50.717043+00:00
-- url     : https://prove2.me/theorems/f2736fd5-5ff3-5d93-83e1-6d51776d47c2
-- title:
--   Sph Eis: adelic Matrix Of Tensor gram conj Transpose mul
-- statement:
--   The Sph Eis construction uses the adelic Matrix Of Tensor gram conj Transpose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousCoreUnitaryGroupEmbedding.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousCoreUnitaryGroupEmbedding.lean#L21-L25

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFrameCols
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImagesStatement
import Definitions.hex_b9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnitaryRationalPointsOfFrameImagesRationalStatement
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryAdelicOfFrameColumnsStatement
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCoreUnitaryGroupEmbedding
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.SphEis

theorem GlobalTheory.SphEis.adelicMatrixOfTensor_gram_conjTranspose_mul {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    {n a b : ℕ} (J : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin a) E) (Y : Matrix (Fin n) (Fin b) E) :
    cT (sigR (AF F) σ) (adMat F X) * adMat F J * adMat F Y = adMat F (cT (σ : E →+* E) X * J * Y) := by sorry
