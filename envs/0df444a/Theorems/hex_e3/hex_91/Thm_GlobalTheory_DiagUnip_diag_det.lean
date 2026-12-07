-- Prove2me | Theorems.hex_e3.hex_91.Thm_GlobalTheory_DiagUnip_diag_det
-- name    : GlobalTheory.DiagUnip.diag_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:03.981793+00:00
-- url     : https://prove2.me/theorems/e391d8f6-d665-514a-afb8-5d47946be410
-- title:
--   Diag Unip: diag det
-- statement:
--   The Diag Unip construction uses the diag det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L16-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionIsPair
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
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.DiagUnip
open Matrix

theorem GlobalTheory.DiagUnip.diag_det {R : Type} [CommRing R] {d : ℕ} (c : R →+* R) (J : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) (β : R)
    (hyx : y ⬝ᵥ J *ᵥ (fun i => c (x i)) = -1) : (GlobalTheory.DblUnip.diagMat c J x y β).det = 1 + c β := by sorry
