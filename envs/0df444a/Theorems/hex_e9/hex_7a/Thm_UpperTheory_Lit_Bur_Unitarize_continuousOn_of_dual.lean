-- Prove2me | Theorems.hex_e9.hex_7a.Thm_UpperTheory_Lit_Bur_Unitarize_continuousOn_of_dual
-- name    : UpperTheory.Lit.Bur.Unitarize.continuousOn_of_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:00:21.693355+00:00
-- url     : https://prove2.me/theorems/e97a67d3-28d7-51ec-a9b5-d3d687ae3538
-- title:
--   Unitarize: continuous On of dual
-- statement:
--   The Unitarize construction uses the continuous On of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/ContIrredCompactUnitaryGroupRepIsUnitarizable.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/ContIrredCompactUnitaryGroupRepIsUnitarizable.lean#L12-L20

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Unitarize

theorem UpperTheory.Lit.Bur.Unitarize.continuousOn_of_dual {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {s : Set X} {f : X → F}
    (h : ∀ l : Module.Dual ℂ F, ContinuousOn (fun x => l (f x)) s) : ContinuousOn f s := by sorry
