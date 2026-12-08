-- Prove2me | Theorems.hex_e3.hex_82.Thm_GlobalTheory_SphEis_ColImg_adMat_gram
-- name    : GlobalTheory.SphEis.ColImg.adMat_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:04:33.577474+00:00
-- url     : https://prove2.me/theorems/e382b693-a45d-59d9-a535-4c2f9c00be95
-- title:
--   Col Img: ad Mat gram
-- statement:
--   The Col Img construction uses the ad Mat gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L123-L126

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImages
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul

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
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.ColImg
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SphEis.ColImg.adMat_gram (σ : E →ₐ[F] E) {n a b : ℕ} (J : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin a) E)
    (Y : Matrix (Fin n) (Fin b) E) (R : Matrix (Fin a) (Fin b) E) (h : cT (σ : E →+* E) X * J * Y = R) :
    cT (sigR (AF F) σ) (adMat F X) * adMat F J * adMat F Y = adMat F R := by sorry
