-- Prove2me | Theorems.hex_f1.hex_55.Thm_GlobalTheory_TwoFacCore_alg
-- name    : GlobalTheory.TwoFacCore.alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:43:20.357024+00:00
-- url     : https://prove2.me/theorems/f1550dd9-0bbb-5268-b1a3-1ca3b501b436
-- title:
--   Two Fac Core: alg
-- statement:
--   The Two Fac Core construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewCayleyInertPlaceStabilizer.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewCayleyInertPlaceStabilizer.lean#L15-L43

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlaceStatement
import Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIdempotentAdelicLatticeModPrimeStatement
import Definitions.hex_8f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceZeroAdeleUnitLatticeAtInertPlaceStatement
import Definitions.hex_a9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizer
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.TwoFacCore

theorem GlobalTheory.TwoFacCore.alg {Q : Type*} [CommRing Q] (k ki β b up um h : Q) (N₀ : ℕ) (hK : k * ki = 1) (hb : β * b = 1)
    (h2 : h + h = 1) (hp : (1 + β) * up = 1) (hm : (1 - β) * um = 1)
    (hD : (k + ki + 1 + 1) ^ (2 * (N₀ + 1)) = (k + ki + 1 + 1) ^ (N₀ + 1)) :
    IsUnit (1 + β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1))) ∧ IsUnit (1 - β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1))) ∧
    IsUnit (1 + β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1)) + k * (1 - β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1)))) := by sorry
