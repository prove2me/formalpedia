-- Prove2me | Theorems.hex_dd.hex_df.Thm_GlobalTheory_SkewToHerm_det_ne_zero_of_hasSig
-- name    : GlobalTheory.SkewToHerm.det_ne_zero_of_hasSig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:54:38.006204+00:00
-- url     : https://prove2.me/theorems/dddf9aec-2721-5fcb-9ac6-b6f3d0862ac6
-- title:
--   Skew To Herm: det ne zero of has Sig
-- statement:
--   The Skew To Herm construction uses the det ne zero of has Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianTwistToHermitian.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianTwistToHermitian.lean#L29-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_det_ne_zero_of_hasSig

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
open GlobalTheory GlobalTheory.SkewToHerm
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem GlobalTheory.SkewToHerm.det_ne_zero_of_hasSig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (r s : ℕ) (h : HasSig M r s) : M.det ≠ 0 := by sorry
