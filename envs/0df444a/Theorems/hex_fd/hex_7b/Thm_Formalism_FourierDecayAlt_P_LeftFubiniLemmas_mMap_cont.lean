-- Prove2me | Theorems.hex_fd.hex_7b.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_mMap_cont
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.mMap_cont
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:12:11.094685+00:00
-- url     : https://prove2.me/theorems/fd7ba151-b965-5bc4-8f0e-7608877f82aa
-- title:
--   Left Fubini Lemmas: m Map cont
-- statement:
--   The Left Fubini Lemmas construction uses the m Map cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L108-L116

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.mMap_cont {X : Type*} [TopologicalSpace X] {f fi : X → Matrix (Fin p) (Fin p) ℂ} {γ : X → B.Mat k ρ}
    (hf : Continuous f) (hfi : Continuous fi) (he : ∀ x, fi x = (f x)ᴴ⁻¹) (hγ : Continuous γ) :
    Continuous (fun x => U.mMap k p ρ (f x) (γ x)) := by sorry
