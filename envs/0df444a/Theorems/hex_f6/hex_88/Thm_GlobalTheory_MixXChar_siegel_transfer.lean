-- Prove2me | Theorems.hex_f6.hex_88.Thm_GlobalTheory_MixXChar_siegel_transfer
-- name    : GlobalTheory.MixXChar.siegel_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:06:47.313567+00:00
-- url     : https://prove2.me/theorems/f688a7fe-6811-59c7-bb93-3693abc9b78c
-- title:
--   Mix XChar: siegel transfer
-- statement:
--   The Mix XChar construction uses the siegel transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneVanish.lean#L71-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneVanish.lean#L71-L112

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegelStatement
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpaceStatement
import Definitions.hex_2f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantFormStatement
import Definitions.hex_47.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOneStatement
import Definitions.hex_04.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionLeviStatement
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesBoundTupleStatement
import Definitions.hex_4b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundTupleStatement
import Definitions.hex_d8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneVanish
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.MixXChar
open GlobalTheory GlobalTheory.MixXChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.MixXChar.siegel_transfer {a b : ℕ} {JA : Matrix (Fin a) (Fin a) E} {JB : Matrix (Fin b) (Fin b) E} {κ : Type} [Fintype κ]
    {ψ : AddChar (AF F) ℂ} {dd : Darboux (symp (cA σ) (-1) (incM F JA) (dbl (incM F JB))) κ} {χ : Chr F E}
    {omd : UG (cA σ) (dbl (incM F JB)) →* Module.End ℂ ((κ → AF F) → ℂ)}
    (h : IsUWeilSplit (cA σ) (adeleClass F) ψ (-1) (incM F JA) (dbl (incM F JB)) dd χ (diagCols (Fin b)) omd)
    (g₀ : UG (cA σ) (dbl (incM F JB))) (l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) (hl : l ∈ (adeleClass F).adm κ)
    (hinv : ∀ z : Matrix (Fin a) (Fin b) (AE F E), ∀ φ ∈ schA F κ,
      l (dd.rho ψ (z * (g₀.1.1 * (diagCols (Fin b) : Matrix (Fin b ⊕ Fin b) (Fin b) (AE F E)))ᵀ) φ) = l φ)
    (p : UG (cA σ) (dbl (incM F JB))) (t : GL (Fin b) (AE F E))
    (hp : p.1.1 * (g₀.1.1 * (diagCols (Fin b) : Matrix (Fin b ⊕ Fin b) (Fin b) (AE F E))) =
      (g₀.1.1 * (diagCols (Fin b) : Matrix (Fin b ⊕ Fin b) (Fin b) (AE F E))) * t.1) :
    ∀ φ ∈ schA F κ, l (omd p φ) = (χ (Matrix.GeneralLinearGroup.det t) : ℂ) *
        ((((adeleClass F).modu (Units.map (Algebra.norm (AF F) : AE F E →* AF F) (Matrix.GeneralLinearGroup.det t)) : ℝ) ^
          ((Fintype.card (Fin a) : ℝ) / 2) : ℝ) : ℂ) * l φ := by sorry
