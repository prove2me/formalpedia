-- Prove2me | Theorems.hex_db.hex_cc.Thm_GlobalTheory_CompanionTheory_HalfModCompact_nabs_pow_eq
-- name    : GlobalTheory.CompanionTheory.HalfModCompact.nabs_pow_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:38:49.31081+00:00
-- url     : https://prove2.me/theorems/dbcc3a57-87db-5cf3-9a0e-43a34e1d4363
-- title:
--   Half Mod Compact: nabs pow eq
-- statement:
--   The Half Mod Compact construction uses the nabs pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusTrivialOnLeviCompact.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusTrivialOnLeviCompact.lean#L40-L42

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_09.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnLeviCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfModCompact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.HalfModCompact.nabs_pow_eq (y : kˣ) (n : ℕ) : nabs k (y ^ n) = nabs k y ^ n := by sorry
