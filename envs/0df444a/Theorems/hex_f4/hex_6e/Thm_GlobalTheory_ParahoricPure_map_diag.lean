-- Prove2me | Theorems.hex_f4.hex_6e.Thm_GlobalTheory_ParahoricPure_map_diag
-- name    : GlobalTheory.ParahoricPure.map_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:10:00.362015+00:00
-- url     : https://prove2.me/theorems/f46e656a-e897-5066-befb-b95659d38612
-- title:
--   Parahoric Pure: map diag
-- statement:
--   The Parahoric Pure construction uses the map diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L53-L56

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslates
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.ParahoricPure
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r t : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.ParahoricPure.map_diag {k : Type} [CommRing k] (f : O →+* k) (L : Matrix (Fin r) (Fin r) O) :
    (Matrix.fromBlocks L 0 0 (1 : Matrix (Fin t) (Fin t) O)).map f = Matrix.fromBlocks (L.map f) 0 0 1 := by sorry
