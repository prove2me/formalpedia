-- Prove2me | Theorems.hex_f2.hex_72.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_stable_word
-- name    : GlobalTheory.CompanionTheory.RealCount.SpinMap.stable_word
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:31:30.731133+00:00
-- url     : https://prove2.me/theorems/f27230e7-4126-5de6-9d8c-ec10224eafa3
-- title:
--   Spin Map: stable word
-- statement:
--   The Spin Map construction uses the stable word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L74-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpinTensorHighestWeight.lean#L74-L112

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RealCount.SpinMap.stable_word {S : Fin n → Fin n → Module.End ℂ V} (hS : Formalism.REAL.GlRel S) (q : V)
    (hd : ∀ a, ∃ m : ℂ, S a a q = m • q) (hl : ∀ a b, a < b → S b a q = 0)
    (l : List (Fin n × Fin n)) (hw : ∀ p ∈ l, p.2 < p.1) :
    ∀ a b, S a b (wd (tw S) l q) ∈ LinearMap.range (lowL (tw S) q) := by sorry
