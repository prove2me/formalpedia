-- Prove2me | Theorems.hex_e6.hex_aa.Thm_GlobalTheory_DefTransfer_Glob_exists_group
-- name    : GlobalTheory.DefTransfer.Glob.exists_group
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:14:58.63287+00:00
-- url     : https://prove2.me/theorems/e6aa20fd-2cfb-57b8-9137-ac242721715f
-- title:
--   Glob: exists group
-- statement:
--   The Glob construction uses the exists group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoDefiniteUnitaryAdelicUnitaryGroup.lean#L179-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoDefiniteUnitaryAdelicUnitaryGroup.lean#L179-L245

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ab.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDefiniteUnitaryAdelicUnitaryGroup
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefTransfer GlobalTheory.DefTransfer.Glob
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
local notation "F₀" => maximalRealSubfield E
local notation "σ₀" => (IsCMField.complexConj E : E →ₐ[maximalRealSubfield E] E)

theorem GlobalTheory.DefTransfer.Glob.exists_group (J : Matrix (Fin n) (Fin n) E) (M : GL (Fin n) E) (hM : cT (σ₀ : E →+* E) M.val * J * M.val = 1) :
    ∃ j : UA E n ≃ₜ* HA (AF F₀) σ₀ J,
      (∀ x, x ∈ ratU E n ↔ j x ∈ HFinIn (AF F₀) σ₀ J) ∧
      (∀ x, x ∈ finU E n ↔
        bc (Algebra.TensorProduct.map (fstA F₀) (AlgHom.id F₀ E)).toRingHom (HA.mat (AF F₀) σ₀ J (j x)) = 1) ∧
      (∀ x, x ∈ infU E n ↔
        bc (Algebra.TensorProduct.map (sndA F₀) (AlgHom.id F₀ E)).toRingHom (HA.mat (AF F₀) σ₀ J (j x)) = 1) ∧
      (∀ τ θ, IsInfEmb τ θ → ∀ x, infMat σ₀ J θ (j x) =
        (bc τ M).val * (cEmb τ x : Matrix (Fin n) (Fin n) ℂ) * (bc τ M).val⁻¹) ∧
      ∀ x, finMat σ₀ J (j x) =
        M.val.map (Algebra.TensorProduct.includeRight : E →ₐ[F₀] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F₀ ⊗[F₀] E) *
        ((x : GL (Fin n) (Ad E)) : Matrix (Fin n) (Fin n) (Ad E)).map
          (fun a => (GlobalTheory.LFun.finAdEquiv F₀ E).symm (pFin E a)) *
        M.val⁻¹.map (Algebra.TensorProduct.includeRight : E →ₐ[F₀] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F₀ ⊗[F₀] E) := by sorry
