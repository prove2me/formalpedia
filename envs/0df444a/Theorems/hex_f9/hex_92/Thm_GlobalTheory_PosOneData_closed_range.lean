-- Prove2me | Theorems.hex_f9.hex_92.Thm_GlobalTheory_PosOneData_closed_range
-- name    : GlobalTheory.PosOneData.closed_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:53:48.026719+00:00
-- url     : https://prove2.me/theorems/f9921b3f-e305-5211-8b25-28e1325d6455
-- title:
--   Pos One Data: closed range
-- statement:
--   The Pos One Data construction uses the closed range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyBesselPeriodPositionOneData.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyBesselPeriodPositionOneData.lean#L82-L85

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
variable {R : Type} [CommRing R] {n : ℕ} {ε : R}
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {X : Type} [TopologicalSpace X]
  {φ : X → Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.PosOneData.closed_range {m : ℕ} (hε : ε * ε = ε) {M : Matrix (Fin n) (Fin m) R} {L : Matrix (Fin m) (Fin n) R} (h : L * M = 1)
    (hφ : Continuous φ) (v : Fin n → R) : IsClosed {x | ∃ y, ε • (φ x *ᵥ v - v) = ε • M *ᵥ y} := by sorry
