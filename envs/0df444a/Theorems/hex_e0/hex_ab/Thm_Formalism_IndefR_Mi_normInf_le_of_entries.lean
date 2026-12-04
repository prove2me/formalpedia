-- Prove2me | Theorems.hex_e0.hex_ab.Thm_Formalism_IndefR_Mi_normInf_le_of_entries
-- name    : Formalism.IndefR.Mi.normInf_le_of_entries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:08.022497+00:00
-- url     : https://prove2.me/theorems/e0ab3cef-0819-58d9-b344-d6a34848f8d2
-- title:
--   Mi: norm Inf le of entries
-- statement:
--   The Mi construction uses the norm Inf le of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L82-L90

import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7}
variable {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V} {s : GA D A →* GA D T}

theorem Formalism.IndefR.Mi.normInf_le_of_entries (θ : InfFam D) (V : HSp D) (x : GA D V) (B : ℝ)
    (hB : ∀ τ i j, ‖θ τ (infPart D (mt V x i j))‖ ≤ B ∧ ‖θ τ (infPart D (mt V x⁻¹ i j))‖ ≤ B) :
    normInf θ V x ≤ Fintype.card D.what₂.Tau * (V.rank * (V.rank * (B + B))) := by sorry
