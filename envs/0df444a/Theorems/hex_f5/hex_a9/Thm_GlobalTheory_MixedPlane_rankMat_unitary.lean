-- Prove2me | Theorems.hex_f5.hex_a9.Thm_GlobalTheory_MixedPlane_rankMat_unitary
-- name    : GlobalTheory.MixedPlane.rankMat_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:54:11.986212+00:00
-- url     : https://prove2.me/theorems/f5a927b0-ffbd-5b92-bd8a-6f4eeabcc54d
-- title:
--   Mixed Plane: rank Mat unitary
-- statement:
--   The Mixed Plane construction uses the rank Mat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L40-L57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
noncomputable section
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {R : Type} [CommRing R] {N k : Type} [Fintype N] [DecidableEq N] [Fintype k] [DecidableEq k]

theorem GlobalTheory.MixedPlane.rankMat_unitary (c : R →+* R) (hc : ∀ r, c (c r) = r) (D : Matrix N N R) (hD : ∀ i j, c (D j i) = D i j)
    (P : Matrix N k R) (C : Matrix k k R)
    (h : C.map c + Cᵀ + Cᵀ * (Pᵀ * D * P.map c) * C.map c = 0) :
    (rankMat c D P C)ᵀ * D * (rankMat c D P C).map c = D := by sorry
