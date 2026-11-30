-- Prove2me | Theorems.hex_e7.hex_ec.Thm_GlobalTheory_CompanionTheory_FinGLChar_hcChar
-- name    : GlobalTheory.CompanionTheory.FinGLChar.hcChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:57:51.345801+00:00
-- url     : https://prove2.me/theorems/e7ec1531-f034-4291-a93b-ee2411366d13
-- title:
--   Fin GLChar: hc Char
-- statement:
--   The Fin GLChar construction uses the hc Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraCharacter.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraCharacter.lean#L90-L92

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceCompLeftFunLeft
import Definitions.hex_69.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_FrobeniusSumFormula
import Definitions.hex_b9.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Formalism.IrreducibleCountingLemmas.TYPES ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinGLChar
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : ℕ} (b : ι → Fin s) (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K))

theorem GlobalTheory.CompanionTheory.FinGLChar.hcChar : St.HCChar := by sorry
