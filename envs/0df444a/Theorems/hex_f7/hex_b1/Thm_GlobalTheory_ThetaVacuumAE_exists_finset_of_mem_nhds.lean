-- Prove2me | Theorems.hex_f7.hex_b1.Thm_GlobalTheory_ThetaVacuumAE_exists_finset_of_mem_nhds
-- name    : GlobalTheory.ThetaVacuumAE.exists_finset_of_mem_nhds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:46:28.265+00:00
-- url     : https://prove2.me/theorems/f7b125e2-a6bb-5f73-a794-b2a2b7357d7f
-- title:
--   Theta Vacuum AE: exists finset of mem nhds
-- statement:
--   The Theta Vacuum AE construction uses the exists finset of mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFinsetOfMemNhds.lean#L14-L30

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaVacuumAE
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ThetaVacuumAE.exists_finset_of_mem_nhds {F : Type} [Field F] [NumberField F] {N : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F)} (hN : N ∈ 𝓝 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ α ∈ intAf F, (∀ v ∈ S, evalV F v α = 0) → α ∈ N := by sorry
