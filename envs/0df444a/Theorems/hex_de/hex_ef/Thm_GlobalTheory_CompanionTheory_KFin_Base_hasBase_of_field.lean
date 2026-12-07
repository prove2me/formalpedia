-- Prove2me | Theorems.hex_de.hex_ef.Thm_GlobalTheory_CompanionTheory_KFin_Base_hasBase_of_field
-- name    : GlobalTheory.CompanionTheory.KFin.Base.hasBase_of_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:30.25131+00:00
-- url     : https://prove2.me/theorems/deefcf51-b268-5c3c-8844-5672a552f19b
-- title:
--   Base: has Base of field
-- statement:
--   The Base construction uses the has Base of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianHasBase.lean#L28-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHermitianHasBase.lean#L28-L82

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitEqNormCompletionTensorOfIsInertAt
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianValuationSplitCriterionStatement
import Definitions.hex_51.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianSplitRankOneStatement
import Definitions.hex_62.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrderFgIdealProductStatement
import Definitions.hex_a9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeRankOneSplitStatement
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugationInvariantValuationFieldStatement
import Definitions.hex_77.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBaseStatement
import Definitions.hex_c5.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitLocalTensorProductSwapStatement
import Definitions.hex_df.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianHasBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Base

theorem GlobalTheory.CompanionTheory.KFin.Base.hasBase_of_field {k R : Type} [Field k] [CommRing R] [Algebra k R] (c : R →+* R) (𝔬 : Subring R) (W : Valuation R ℝ≥0)
    (hf : ∀ a : R, a ≠ 0 → ∃ b : R, a * b = 1) (hinv : ∀ a, c (c a) = a)
    (hfix : ∀ a, c a = a → ∃ x : k, algebraMap k R x = a)
    (hck : ∀ x : k, c (algebraMap k R x) = algebraMap k R x) (h𝔬 : ∀ a, a ∈ 𝔬 ↔ W a ≤ 1)
    (hWc : ∀ a, W (c a) = W a) (hW0 : ∀ a, W a = 0 → a = 0)
    (hN : ∀ e : k, W (algebraMap k R e) < 1 → ∃ u : k, u * u + u + e = 0) : HasBase c 𝔬 := by sorry
