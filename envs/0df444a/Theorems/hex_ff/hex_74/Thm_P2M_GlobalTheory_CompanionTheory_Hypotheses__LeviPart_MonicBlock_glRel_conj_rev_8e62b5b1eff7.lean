-- Prove2me | Theorems.hex_ff.hex_74.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_glRel_conj_rev_8e62b5b1eff7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_glRel_conj_rev_8e62b5b1eff7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:44:11.902483+00:00
-- url     : https://prove2.me/theorems/ff743c6a-ea1f-59e7-be0c-3e18703979d0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block gl Rel conj rev 8e62b5b1eff7: P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block gl Rel conj rev 8e62b5b1eff7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block gl Rel conj rev 8e62b5b1eff7 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Monic Block gl Rel conj rev 8e62b5b1eff7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerEndMemLeftInv.lean#L379-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerEndMemLeftInv.lean#L379-L389

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreservedStatement
import Definitions.hex_8b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GelfandEigenvalueCasimirScalarStatement
import Definitions.hex_96.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AutomorphicFunctionRestrictBlockStatement
import Definitions.hex_15.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockEmbeddingAdaptedBasisStatement
import Definitions.hex_fe.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisBlockEntriesStatement
import Definitions.hex_ab.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntriesStatement
import Definitions.hex_9d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntriesStatement
import Definitions.hex_88.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_OrthogonalSubspaceWittFrameExtensionStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerEndMemLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.MonicBlock
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_glRel_conj_rev_8e62b5b1eff7 (P Q : Matrix (Fin n) (Fin n) ℂ) (hQP : Q * P = 1) :
    Formalism.REAL.GlRel (fun p q : Fin n => -(P * Matrix.single q.rev p.rev (1 : ℂ) * Q)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«MonicBlock».«glRel_conj_rev» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_MonicBlock_glRel_conj_rev_8e62b5b1eff7
