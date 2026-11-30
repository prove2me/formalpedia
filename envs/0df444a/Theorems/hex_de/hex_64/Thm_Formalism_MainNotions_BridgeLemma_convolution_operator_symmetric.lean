-- Prove2me | Theorems.hex_de.hex_64.Thm_Formalism_MainNotions_BridgeLemma_convolution_operator_symmetric
-- name    : Formalism.MainNotions.BridgeLemma.convolution_operator_symmetric
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:17:12.455612+00:00
-- url     : https://prove2.me/theorems/de644288-eab0-4703-bc5f-77f824eac7e6
-- title:
--   Bridge Lemma: convolution operator symmetric
-- statement:
--   The Bridge Lemma construction uses the convolution operator symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L288-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L288-L299

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
variable {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [CompleteSpace Hp]

theorem Formalism.MainNotions.BridgeLemma.convolution_operator_symmetric [μ.IsInvInvariant] (φ : G → ℂ) (hA : ∀ g, star (φ g⁻¹) = φ g) (π : G →* (Hp →L[ℂ] Hp))
    (hU : ∀ g x, ‖π g x‖ = ‖x‖) (P : Hp →L[ℂ] Hp) (hP : IsOpIntA μ π φ P) (x y : Hp) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by sorry
