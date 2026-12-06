-- Prove2me | Theorems.hex_f1.hex_58.Thm_GlobalTheory_TwOrbFin_bnd_finset
-- name    : GlobalTheory.TwOrbFin.bnd_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:45:43.783917+00:00
-- url     : https://prove2.me/theorems/f158a2f5-e7d9-5f59-a22b-dce240711747
-- title:
--   Tw Orb Fin: bnd finset
-- statement:
--   The Tw Orb Fin construction uses the bnd finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTwistedDoubleCosetsLocal.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTwistedDoubleCosetsLocal.lean#L30-L31

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_63.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLeftCosetRepresentativesStatement
import Definitions.hex_31.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecompositionStatement
import Definitions.hex_2b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecompositionStatement
import Definitions.hex_a2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedDoubleCosetsLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TwOrbFin
variable {H : Type} [Group H]
variable {K₀ : Subgroup H}

theorem GlobalTheory.TwOrbFin.bnd_finset (S : Finset H) : Bnd K₀ {g | ∃ s ∈ S, ∃ k ∈ K₀, g = s * k} := by sorry
