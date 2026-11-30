-- Prove2me | Theorems.hex_e5.hex_7e.Thm_UpperTheory_ConvolutionTheory_Loc_BallG_exists_radius
-- name    : UpperTheory.ConvolutionTheory.Loc.BallG.exists_radius
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:34:24.276973+00:00
-- url     : https://prove2.me/theorems/e57e1195-6077-591a-a054-9fc26b14f8b5
-- title:
--   Ball G: exists radius
-- statement:
--   The Ball G construction uses the exists radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ValuationNatCastLeOne.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ValuationNatCastLeOne.lean#L155-L157

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc UpperTheory.ConvolutionTheory.Loc.BallG
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}

theorem UpperTheory.ConvolutionTheory.Loc.BallG.exists_radius {w : ValueGroupWithZero E} (hw : w ≠ 0) : ∃ r : ValueGroupWithZero E, 0 < r ∧ r < w := by sorry
