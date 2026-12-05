-- Prove2me | Theorems.hex_e9.hex_31.Thm_GlobalTheory_VolAt_ClosureLat_exists_doubleIndex_box_subset_nhds_const_of_antitone
-- name    : GlobalTheory.VolAt.ClosureLat.exists_doubleIndex_box_subset_nhds_const_of_antitone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:42:13.342615+00:00
-- url     : https://prove2.me/theorems/e931d1d3-5692-5913-a2cd-8dc49de9215c
-- title:
--   Closure Lat: exists double Index box subset nhds const of antitone
-- statement:
--   The Closure Lat construction uses the exists double Index box subset nhds const of antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureIffMapMemMatrixHomLatticeCompletion.lean#L164-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureIffMapMemMatrixHomLatticeCompletion.lean#L164-L168

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureIffMapMemMatrixHomLatticeCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolAt
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix
open GlobalTheory.VolAt.ClosureLat
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.VolAt.ClosureLat.exists_doubleIndex_box_subset_nhds_const_of_antitone {ι κ : Type} [Fintype ι] [Fintype κ] (x : X) (B : ℕ → Set X) (hB : Antitone B)
    (h : ∀ U ∈ nhds x, ∃ n, B n ⊆ U) (V : Set (ι → κ → X)) (hV : V ∈ nhds (fun _ _ => x)) :
    ∃ n, {d : ι → κ → X | ∀ i j, d i j ∈ B n} ⊆ V := by sorry
