-- Prove2me | Theorems.hex_f5.hex_7b.Thm_GlobalTheory_FinWeil_Vacuum_vacuum_fixed_span
-- name    : GlobalTheory.FinWeil.Vacuum.vacuum_fixed_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:15:33.345604+00:00
-- url     : https://prove2.me/theorems/f57bb972-a075-5be3-b56f-2b965a04114f
-- title:
--   Vacuum: vacuum fixed span
-- statement:
--   The Vacuum construction uses the vacuum fixed span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdelicWeilVacuumFixedAndTranslatesSpan.lean#L57-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdelicWeilVacuumFixedAndTranslatesSpan.lean#L57-L90

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergRelativeIndexCompletedStandardNeZeroStatement
import Definitions.hex_8c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticePropertiesStatement
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanHeisenbergTranslatesVacuumEqTopStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_f0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdelicWeilVacuumFixedAndTranslatesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.Vacuum

theorem GlobalTheory.FinWeil.Vacuum.vacuum_fixed_span : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' : ℕ) w γ WA, GlobalTheory.FinWeil.IsModel D cc δ N N' w γ WA → ∀ e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'), e0 ≠ 0 → ∃ h : e0 ∈ TTs D (tor0 D cc δ) N N', Fixes WA (latA D cc N N') ⟨e0, h⟩ ∧ Submodule.span ℂ (Set.range fun ζ => WA ζ ⟨e0, h⟩) = ⊤ := by sorry
