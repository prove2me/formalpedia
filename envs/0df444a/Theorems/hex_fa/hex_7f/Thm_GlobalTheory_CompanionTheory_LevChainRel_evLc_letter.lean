-- Prove2me | Theorems.hex_fa.hex_7f.Thm_GlobalTheory_CompanionTheory_LevChainRel_evLc_letter
-- name    : GlobalTheory.CompanionTheory.LevChainRel.evLc_letter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:09.412533+00:00
-- url     : https://prove2.me/theorems/fa7f807c-9211-5e76-a242-937668cdb08d
-- title:
--   Lev Chain Rel: ev Lc letter
-- statement:
--   The Lev Chain Rel construction uses the ev Lc letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L358-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L358-L362

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.evLc_letter {lev : Fin n → ℕ} (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool) {p q : Fin n}
    (h : lev p = lev q) : evLc lev E1 E2 (FreeAlgebra.ι ℂ (s, p, q)) = Tc lev E1 E2 s p q := by sorry
