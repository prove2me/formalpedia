-- Prove2me | Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_WordCount_ofFn_term_cons
-- name    : GlobalTheory.CompanionTheory.WordCount.ofFn_term_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:54:58.586268+00:00
-- url     : https://prove2.me/theorems/e9d80940-1f34-5584-8602-94f68e6585cf
-- title:
--   Word Count: of Fn term cons
-- statement:
--   The Word Count construction uses the of Fn term cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L192-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L192-L208

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordCount
variable {α : Type*}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.WordCount.ofFn_term_cons (Δ : Segment k) : ∃ B : List (IrrGL k), List.ofFn Δ.term = Δ.first :: B ∧
    B.length + 1 = Δ.len ∧ ∀ a ∈ B, ∃ n : ℕ, 0 < n ∧ a = Δ.first.nu (n : ℂ) := by sorry
