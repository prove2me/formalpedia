-- Prove2me | Theorems.hex_f8.hex_e5.Thm_GlobalTheory_CompanionTheory_CoeffBound_exists_coordinates
-- name    : GlobalTheory.CompanionTheory.CoeffBound.exists_coordinates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:58:41.766131+00:00
-- url     : https://prove2.me/theorems/f8e507c8-dd45-5ffe-88c1-7b588674f068
-- title:
--   Coeff Bound: exists coordinates
-- statement:
--   The Coeff Bound construction uses the exists coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientHeckeDecay.lean#L38-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientHeckeDecay.lean#L38-L61

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_42.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormPowLeOfEigenvaluesLt
import Definitions.hex_ee.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactKm
import Definitions.hex_26.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorExists
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCoweightAntitonePairingSum
import Definitions.hex_fb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCoweightAdditiveFundamental
import Definitions.hex_40.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoeffBound

theorem GlobalTheory.CompanionTheory.CoeffBound.exists_coordinates (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] :
    ∃ (d : ℕ) (e : W ≃ₗ[ℂ] (Fin d → ℂ))
      (φ : Module.End ℂ W →ₐ[ℂ] ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ))),
      (∀ (S : Module.End ℂ W) (x : W), φ S (e x) = e (S x)) ∧
      ∀ (S : Module.End ℂ W) (μ : ℂ),
        Module.End.HasEigenvalue ((φ S : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : Module.End ℂ (Fin d → ℂ)) μ →
          S.HasEigenvalue μ := by sorry
