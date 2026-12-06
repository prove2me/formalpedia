-- Prove2me | Theorems.hex_fe.hex_76.Thm_GlobalTheory_ThK_TorusCentre_det_ne_zero_of_isSkew
-- name    : GlobalTheory.ThK.TorusCentre.det_ne_zero_of_isSkew
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:43:54.948296+00:00
-- url     : https://prove2.me/theorems/fe769b99-9f5c-5e06-80e2-311b39c4449e
-- title:
--   Torus Centre: det ne zero of is Skew
-- statement:
--   The Torus Centre construction uses the det ne zero of is Skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L13-L34

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.TorusCentre.det_ne_zero_of_isSkew {B : Base F E} {d₁ : ℕ} {W₁ : Spc F E d₁} {r s : ℕ} (h : W₁.IsSkew σ B r s) :
    W₁.J.det ≠ 0 := by sorry
