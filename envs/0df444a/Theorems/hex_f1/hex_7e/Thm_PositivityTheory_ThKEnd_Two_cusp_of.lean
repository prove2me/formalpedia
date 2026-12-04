-- Prove2me | Theorems.hex_f1.hex_7e.Thm_PositivityTheory_ThKEnd_Two_cusp_of
-- name    : PositivityTheory.ThKEnd.Two.cusp_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:05.792132+00:00
-- url     : https://prove2.me/theorems/f17e6f82-58f5-5797-aa21-c11edcdd3865
-- title:
--   Two: cusp of
-- statement:
--   The Two construction uses the cusp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L190-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L190-L218

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (Φ : R ≃+* AdeleRing (𝓞 K) K)
  (hΦ : Continuous Φ) (hΦ' : Continuous Φ.symm) {inc : K →+* R} (hi : ∀ x, Φ (inc x) = algebraMap K _ x)
include hΦ hΦ' hi

theorem PositivityTheory.ThKEnd.Two.cusp_of {u : Rˣ} (hu : 2 * pI K (Φ (u⁻¹).1) = 1) (hu' : pF K (Φ (u⁻¹).1) = 1) :
    Cusp (Matrix.SpecialLinearGroup.map (n := Fin 2) inc).range uni (dia u) := by sorry
