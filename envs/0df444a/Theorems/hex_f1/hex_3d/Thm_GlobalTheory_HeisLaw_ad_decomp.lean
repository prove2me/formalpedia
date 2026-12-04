-- Prove2me | Theorems.hex_f1.hex_3d.Thm_GlobalTheory_HeisLaw_ad_decomp
-- name    : GlobalTheory.HeisLaw.ad_decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:20.870706+00:00
-- url     : https://prove2.me/theorems/f13d1280-8a18-527a-ada6-8602db88baaf
-- title:
--   Heis Law: ad decomp
-- statement:
--   The Heis Law construction uses the ad decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentActionCocycle.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentActionCocycle.lean#L74-L89

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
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
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.HeisLaw.ad_decomp (d : FJDat L A B ι) (x : Fin B.rank → AE D) :
    ∃ (c : Fin d.ρ → AE D) (a : Fin A.rank → AE D) (c' : Fin d.ρ → AE D),
      x = ∑ l, c l • vecA B (d.e l) + iA ι a + ∑ l, c' l • vecA B (d.f l) := by sorry
