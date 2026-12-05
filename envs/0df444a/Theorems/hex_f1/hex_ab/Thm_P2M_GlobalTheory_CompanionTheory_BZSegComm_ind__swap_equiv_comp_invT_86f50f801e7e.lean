-- Prove2me | Theorems.hex_f1.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
-- name    : P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:07:03.184878+00:00
-- url     : https://prove2.me/theorems/f1ab5ff4-f639-5a92-8832-bc9029b8c1cd
-- title:
--   P2 M Global Theory Companion Theory BZSeg Comm ind  swap equiv comp inv T 86f50f801e7e: P2 M Global Theory Companion Theory BZSeg Comm ind  swap equiv comp inv T 86f50f801e7e
-- statement:
--   The P2 M Global Theory Companion Theory BZSeg Comm ind  swap equiv comp inv T 86f50f801e7e construction uses the P2 M Global Theory Companion Theory BZSeg Comm ind  swap equiv comp inv T 86f50f801e7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedCommuteOfIrreducible.lean#L139-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedCommuteOfIrreducible.lean#L139-L151

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e (e₁ : a ⊕ b ≃ n) (e₂ : b ⊕ a ≃ n)
    (ρ : Representation ℂ (GL a k × GL b k) W) :
    Nonempty ((ind₂ e₂ ((ρ.comp (invTProd k a b)).comp
        (MulEquiv.prodComm : GL b k × GL a k ≃* GL a k × GL b k).toMonoidHom)).Equiv
      ((ind₂ e₁ ρ).comp (invT : GL n k →* GL n k))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZSegComm».«ind₂_swap_equiv_comp_invT» := P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
