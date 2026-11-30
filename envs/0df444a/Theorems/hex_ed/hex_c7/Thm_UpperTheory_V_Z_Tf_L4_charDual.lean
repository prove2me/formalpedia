-- Prove2me | Theorems.hex_ed.hex_c7.Thm_UpperTheory_V_Z_Tf_L4_charDual
-- name    : UpperTheory.V.Z.Tf.L4.charDual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:27:19.182866+00:00
-- url     : https://prove2.me/theorems/edc7908a-5824-5791-a141-d4f9548875ff
-- title:
--   L4: char Dual
-- statement:
--   The L4 construction uses the char Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4HoweTheory/CharDual.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4HoweTheory/CharDual.lean#L7-L32

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_ad.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_CharDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.V.Z.Tf.L4.charDual :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (ϖ : Eˣ), valuation E (ϖ : E) = uniformizer E → ∀ (ψ₀ ψ : AddChar E Circle) (d e : ℤ), HasConductor ψ₀ (ϖ ^ d) → HasConductor ψ (ϖ ^ e) →
  ∃ β : Eˣ, valuation E (β : E) = valuation E ((ϖ ^ (d - e) : Eˣ) : E) ∧ ∀ x, ψ x = ψ₀ (β * x) := by sorry
