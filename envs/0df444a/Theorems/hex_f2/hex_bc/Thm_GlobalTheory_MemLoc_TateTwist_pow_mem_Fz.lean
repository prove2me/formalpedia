-- Prove2me | Theorems.hex_f2.hex_bc.Thm_GlobalTheory_MemLoc_TateTwist_pow_mem_Fz
-- name    : GlobalTheory.MemLoc.TateTwist.pow_mem_Fz
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:40:57.687958+00:00
-- url     : https://prove2.me/theorems/f2bc7f0d-4c71-5563-a394-4ce78b0b2a11
-- title:
--   Tate Twist: pow mem Fz
-- statement:
--   The Tate Twist construction uses the pow mem Fz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfTateTwistInvariantFiniteExtension.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfTateTwistInvariantFiniteExtension.lean#L19-L20

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.TateTwist.pow_mem_Fz (z : Om l) (k : ℕ) : z ^ k ∈ Fz z := by sorry
