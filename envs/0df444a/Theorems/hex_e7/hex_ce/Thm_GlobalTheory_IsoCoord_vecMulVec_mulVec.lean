-- Prove2me | Theorems.hex_e7.hex_ce.Thm_GlobalTheory_IsoCoord_vecMulVec_mulVec
-- name    : GlobalTheory.IsoCoord.vecMulVec_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:02:41.253237+00:00
-- url     : https://prove2.me/theorems/e7cefa66-f31f-5c4e-b711-ab53adf9d774
-- title:
--   Iso Coord: vec Mul Vec mul Vec
-- statement:
--   The Iso Coord construction uses the vec Mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalLiftSurjective.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalLiftSurjective.lean#L21-L25

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_4e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponents
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalLiftSurjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairLoc
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.IsoCoord
open Matrix
variable {R : Type} [CommRing R]

theorem GlobalTheory.IsoCoord.vecMulVec_mulVec {m n k l : Type} [Fintype n] [Fintype l] (A : Matrix m n R) (C : Matrix k l R)
    (p : n → R) (q : l → R) : vecMulVec (A *ᵥ p) (C *ᵥ q) = A * vecMulVec p q * Cᵀ := by sorry
