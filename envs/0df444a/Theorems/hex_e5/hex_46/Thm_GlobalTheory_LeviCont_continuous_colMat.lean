-- Prove2me | Theorems.hex_e5.hex_46.Thm_GlobalTheory_LeviCont_continuous_colMat
-- name    : GlobalTheory.LeviCont.continuous_colMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:20:01.475654+00:00
-- url     : https://prove2.me/theorems/e54632b4-7b66-5e79-b327-fa35f1c4871a
-- title:
--   Levi Cont: continuous col Mat
-- statement:
--   The Levi Cont construction uses the continuous col Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLevi.lean#L41-L49

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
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
open GlobalTheory GlobalTheory.LeviCont

theorem GlobalTheory.LeviCont.continuous_colMat {n₁ : ℕ} {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (C : Matrix (Fin (n₁ + 2)) (Fin n₁) A) (x y : Fin (n₁ + 2) → A) :
    Continuous fun M : Matrix (Fin n₁) (Fin n₁) A => colMat (C * M) x y := by sorry
