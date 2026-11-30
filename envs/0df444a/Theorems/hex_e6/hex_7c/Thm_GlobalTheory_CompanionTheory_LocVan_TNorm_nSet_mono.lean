-- Prove2me | Theorems.hex_e6.hex_7c.Thm_GlobalTheory_CompanionTheory_LocVan_TNorm_nSet_mono
-- name    : GlobalTheory.CompanionTheory.LocVan.TNorm.nSet_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:06:31.193449+00:00
-- url     : https://prove2.me/theorems/e67c87e8-0a26-5388-8a61-82ff19a40c78
-- title:
--   TNorm: n Set mono
-- statement:
--   The TNorm construction uses the n Set mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizer.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizer.lean#L27-L30

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.TNorm
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.TNorm.nSet_mono (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) {C C' : Set (GL (Fin n) ℂ)} (h : C ⊆ C') :
    nSet W₁ W₂ C ⊆ nSet W₁ W₂ C' := by sorry
