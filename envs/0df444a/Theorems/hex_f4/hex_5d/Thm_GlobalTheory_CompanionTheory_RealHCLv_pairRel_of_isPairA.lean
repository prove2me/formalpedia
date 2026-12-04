-- Prove2me | Theorems.hex_f4.hex_5d.Thm_GlobalTheory_CompanionTheory_RealHCLv_pairRel_of_isPairA
-- name    : GlobalTheory.CompanionTheory.RealHCLv.pairRel_of_isPairA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:17:34.154283+00:00
-- url     : https://prove2.me/theorems/f45d4b00-f4a8-5302-9417-9c1afc886552
-- title:
--   Real HCLv: pair Rel of is Pair A
-- statement:
--   The Real HCLv construction uses the pair Rel of is Pair A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L318-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L318-L319

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
import Definitions.hex_cb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealHCLv
open PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealHCLv.pairRel_of_isPairA {V : Type} [AddCommGroup V] [Module ℂ V] {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (h : IsPairA E1 E2) : GlobalTheory.CompanionTheory.PairMult.PairRel E1 E2 := by sorry
