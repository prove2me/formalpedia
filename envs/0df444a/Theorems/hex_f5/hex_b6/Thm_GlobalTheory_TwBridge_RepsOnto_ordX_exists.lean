-- Prove2me | Theorems.hex_f5.hex_b6.Thm_GlobalTheory_TwBridge_RepsOnto_ordX_exists
-- name    : GlobalTheory.TwBridge.RepsOnto.ordX_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T05:38:37.537083+00:00
-- url     : https://prove2.me/theorems/f5b62b18-1973-5800-921b-84c3f707c684
-- title:
--   Reps Onto: ord X exists
-- statement:
--   The Reps Onto construction uses the ord X exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRationalDoubleCosetRepresentativeBounds.lean#L158-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRationalDoubleCosetRepresentativeBounds.lean#L158-L162

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_d0.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NormalRepresentationLattice
import Definitions.hex_65.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralTwistPrimeEqDeepFiniteSumStatement
import Definitions.hex_98.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EntriesWellDefined
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeClasses
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatNeZeroOfMemR
import Definitions.hex_25.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueCompletionMatrixOfRationalTwistAut
import Definitions.hex_13.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalDoubleCosetRepresentativeBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.RepsOnto
open GlobalTheory.SymBridge GlobalTheory.TwBridge.MatGL

theorem GlobalTheory.TwBridge.RepsOnto.ordX_exists (R : Ranks) (j : ℕ) : ∃ e : XIx (Fin R.k) (Fin R.t) j ≃ Fin (R.N j), IsOrd xPos e := by sorry
