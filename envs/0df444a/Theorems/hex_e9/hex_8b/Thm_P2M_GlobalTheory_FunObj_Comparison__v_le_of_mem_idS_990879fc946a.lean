-- Prove2me | Theorems.hex_e9.hex_8b.Thm_P2M_GlobalTheory_FunObj_Comparison__v_le_of_mem_idS_990879fc946a
-- name    : P2M_GlobalTheory_FunObj_Comparison__v_le_of_mem_idS_990879fc946a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:56.756317+00:00
-- url     : https://prove2.me/theorems/e98ba445-b618-5d10-80df-5b9afdf415a0
-- title:
--   P2 M Global Theory Fun Obj Comparison  v le of mem id S 990879fc946a: P2 M Global Theory Fun Obj Comparison  v le of mem id S 990879fc946a
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  v le of mem id S 990879fc946a construction uses the P2 M Global Theory Fun Obj Comparison  v le of mem id S 990879fc946a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L35-L47

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem P2M_GlobalTheory_FunObj_Comparison__v_le_of_mem_idS_990879fc946a {w : Pl D.host.E} {e : ℕ} {𝔪 : Ideal (𝓞 D.host.E)} (h : 𝔪 ≤ w.asIdeal ^ e) {s : OA D}
    (hs : s ∈ idS D.host.F 𝔪) : Valued.v (cpt (D := D) w s.1) ≤ WithZero.exp (-(e : ℤ)) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«v_le_of_mem_idS» := P2M_GlobalTheory_FunObj_Comparison__v_le_of_mem_idS_990879fc946a
