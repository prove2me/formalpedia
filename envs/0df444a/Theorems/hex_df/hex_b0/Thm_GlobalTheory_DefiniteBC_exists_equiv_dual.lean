-- Prove2me | Theorems.hex_df.hex_b0.Thm_GlobalTheory_DefiniteBC_exists_equiv_dual
-- name    : GlobalTheory.DefiniteBC.exists_equiv_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:34:53.279312+00:00
-- url     : https://prove2.me/theorems/dfb0448d-8993-5cfd-bfea-20632a7eab7b
-- title:
--   Definite BC: exists equiv dual
-- statement:
--   The Definite BC construction uses the exists equiv dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitAtOfIsSplitPl.lean#L21-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitAtOfIsSplitPl.lean#L21-L68

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.DefiniteBC
open GlobalTheory.Branching GlobalTheory.ValCmp

theorem GlobalTheory.DefiniteBC.exists_equiv_dual {m : ℕ} (lam : DomWeight (m + 1)) :
    ∃ κ : nablaSq ℂ (m + 1) lam ≃ₗ[ℂ] nablaSq ℂ (m + 1) lam.dual, ∀ g f,
      κ (sqRep ℂ (m + 1) lam g f) = sqRep ℂ (m + 1) lam.dual (inside₂ ℂ (m + 1) g) (κ f) := by sorry
