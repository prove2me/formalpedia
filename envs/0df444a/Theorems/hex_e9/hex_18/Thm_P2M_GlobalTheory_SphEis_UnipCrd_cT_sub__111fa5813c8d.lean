-- Prove2me | Theorems.hex_e9.hex_18.Thm_P2M_GlobalTheory_SphEis_UnipCrd_cT_sub__111fa5813c8d
-- name    : P2M_GlobalTheory_SphEis_UnipCrd_cT_sub__111fa5813c8d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:20:13.639483+00:00
-- url     : https://prove2.me/theorems/e91891e0-5aeb-5517-9cb4-15550cd73c41
-- title:
--   P2 M Global Theory Sph Eis Unip Crd c T sub  111fa5813c8d: P2 M Global Theory Sph Eis Unip Crd c T sub  111fa5813c8d
-- statement:
--   The P2 M Global Theory Sph Eis Unip Crd c T sub  111fa5813c8d construction uses the P2 M Global Theory Sph Eis Unip Crd c T sub  111fa5813c8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentRadicalPointWithCoords.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentRadicalPointWithCoords.lean#L22-L23

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImagesStatement
import Definitions.hex_ce.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicUnipotentRadicalIffFrameStatement
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoords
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
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.UnipCrd
variable {R : Type} [CommRing R] (s : R →+* R) {n : ℕ} (A : Matrix (Fin n) (Fin n) R)

theorem P2M_GlobalTheory_SphEis_UnipCrd_cT_sub__111fa5813c8d {p q : Type} (M N : Matrix p q R) : cT s (M - N) = cT s M - cT s N := by sorry

alias «GlobalTheory».«SphEis».«UnipCrd».«cT_sub'» := P2M_GlobalTheory_SphEis_UnipCrd_cT_sub__111fa5813c8d
