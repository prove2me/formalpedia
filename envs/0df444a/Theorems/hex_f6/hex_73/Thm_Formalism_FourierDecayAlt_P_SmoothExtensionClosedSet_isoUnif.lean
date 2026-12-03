-- Prove2me | Theorems.hex_f6.hex_73.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_isoUnif
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.isoUnif
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:00:45.363053+00:00
-- url     : https://prove2.me/theorems/f673ef9d-9ec7-5be9-aa25-5339c004e0ea
-- title:
--   Smooth Extension Closed Set: iso Unif
-- statement:
--   The Smooth Extension Closed Set construction uses the iso Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L122-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L122-L154

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.isoUnif {X : Type*} [TopologicalSpace X] (H : Matrix (Fin n) (Fin n) ℂ) (hH : Hᴴ = H)
    (hHH : H * H = 1) (m : X → ι → Fin n → ℂ) (Kx : Set X) (hK : IsCompact Kx) (hm : ContinuousOn m Kx)
    (hdet : ∀ x ∈ Kx, IsUnit (gramOf H (m x)).det)
    (hpsd : ∀ x ∈ Kx, ∀ v, (∀ i, herm H v (m x i) = 0) → 0 ≤ (herm H v v).re) :
    ∃ C : ℝ, ∀ x ∈ Kx, ∀ s : Matrix (Fin n) (Fin n) ℂ, sᴴ * H * s = H → ∀ K : ℝ, 0 ≤ K →
      (∀ i, nsq (s *ᵥ m x i) ≤ K) → ∀ v, nsq (s *ᵥ v) ≤ C * (1 + K) ^ 2 * nsq v := by sorry
