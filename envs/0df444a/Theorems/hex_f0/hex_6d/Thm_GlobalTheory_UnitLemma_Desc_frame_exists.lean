-- Prove2me | Theorems.hex_f0.hex_6d.Thm_GlobalTheory_UnitLemma_Desc_frame_exists
-- name    : GlobalTheory.UnitLemma.Desc.frame_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:15:37.852013+00:00
-- url     : https://prove2.me/theorems/f06d51ca-981f-52ec-9705-bc8ac032a44d
-- title:
--   Desc: frame exists
-- statement:
--   The Desc construction uses the frame exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearLatticeCountDescentProof.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearLatticeCountDescentProof.lean#L26-L38

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_bc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DltEqZero
import Definitions.hex_47.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPolyStatement
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutionIdempotentDecompositionOfSeparableCharStatement
import Definitions.hex_55.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlusElementEtaNormNegOneStatement
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniformizerIdempotentFrameProdStatement
import Definitions.hex_f8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RhoProdFiniteAlgebraWithInvolutionStatement
import Definitions.hex_c0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCharacterOnIdempotentPartFramePropertiesStatement
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignedInvolutionStableLatticeSumEqAlternatingSumStatement
import Definitions.hex_b3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCharacterOnIdempotentPartOrthogonalityClasseStatement
import Definitions.hex_5b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardClProdFiniteAlgebraWithInvolutionStatement
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCharacterOnIdempotentPartProdInlStatement
import Definitions.hex_40.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoSignedLatticeSumSubNormCharacterMulStatement
import Definitions.hex_de.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoSignedLatticeSumProductSubFactorsStatement
import Definitions.hex_50.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearLatticeCountDescentProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc Polynomial Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Desc
open Classical

theorem GlobalTheory.UnitLemma.Desc.frame_exists (K : UQ) (B : InvAlg K) (hs : B.P.Separable) :
    ∃ (ι : Type) (_ : Fintype ι) (e π : ι → B.A) (S : Finset ι), IsFrame B e π S := by sorry
