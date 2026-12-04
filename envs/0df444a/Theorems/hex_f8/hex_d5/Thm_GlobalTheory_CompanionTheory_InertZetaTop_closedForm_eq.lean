-- Prove2me | Theorems.hex_f8.hex_d5.Thm_GlobalTheory_CompanionTheory_InertZetaTop_closedForm_eq
-- name    : GlobalTheory.CompanionTheory.InertZetaTop.closedForm_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:58.49188+00:00
-- url     : https://prove2.me/theorems/f8d57934-58d4-53a8-a5e0-d606f75527be
-- title:
--   Inert Zeta Top: closed Form eq
-- statement:
--   The Inert Zeta Top construction uses the closed Form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/UnramDoublingInert.lean#L84-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/UnramDoublingInert.lean#L84-L107

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_2e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumSpherical
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExistsStatement
import Definitions.hex_41.hex_48.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_FractionExistsOfSmithStatement
import Definitions.hex_de.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CompletionExistsStatement
import Definitions.hex_3c.hex_98.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_AdditiveVectorExistsStatement
import Definitions.hex_0d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DualPairingExistsStatement
import Definitions.hex_19.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SpanEqualityStatement
import Definitions.hex_46.hex_89.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeisenbergMatrixFactsStatement
import Definitions.hex_2d.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_PointwiseOfSpanHeisenbergStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LatticeIndexOfSmithStatement
import Definitions.hex_27.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_TraceIndexFormulaStatement
import Definitions.hex_9f.hex_da.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmallCornerOfHeisenbergDualStatement
import Definitions.hex_f4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CountOfHeisenbergIndexStatement
import Definitions.hex_81.hex_73.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LeviDecompositionExistsStatement
import Definitions.hex_26.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetSurjectiveOfLeviStatement
import Definitions.hex_92.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetInjectiveStatement
import Definitions.hex_b9.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalTransitiveOfLeviStatement
import Definitions.hex_86.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmallRankBoundStatement
import Definitions.hex_2b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetIntegralStatement
import Definitions.hex_c1.hex_63.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DoubleCosetSwapStatement
import Definitions.hex_17.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GeneratingFunctionIdentityStatement
import Definitions.hex_f6.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_RecursionIdentityStatement
import Definitions.hex_86.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_UnramDoublingInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix MeasureTheory GlobalTheory.SatakeWeyl GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables GlobalTheory GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZetaTop
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {q n : ℕ}

theorem GlobalTheory.CompanionTheory.InertZetaTop.closedForm_eq {q : ℕ} (hq : q ≠ 0) (n m : ℕ) (ε s : ℂ) (α : Fin (n / 2) → ℂˣ) (hε : ε = (-1) ^ m) :
    closedForm q n (varX q n ε s) (varY q ε s) α = stdL q n α ε (s + 1 / 2) / dFac q n m s := by sorry
