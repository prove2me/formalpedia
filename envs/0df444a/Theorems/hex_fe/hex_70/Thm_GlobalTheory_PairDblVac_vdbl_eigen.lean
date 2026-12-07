-- Prove2me | Theorems.hex_fe.hex_70.Thm_GlobalTheory_PairDblVac_vdbl_eigen
-- name    : GlobalTheory.PairDblVac.vdbl_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:41:21.918918+00:00
-- url     : https://prove2.me/theorems/fe700a19-0568-5e53-bf94-71d0642a8827
-- title:
--   Pair Dbl Vac: vdbl eigen
-- statement:
--   The Pair Dbl Vac construction uses the vdbl eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenEqOneOfDiag.lean#L240-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenEqOneOfDiag.lean#L240-L309

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumHeisenbergEigenDoubledLattice
import Definitions.hex_5d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledStabilizerWeilOperatorTransportsLatticeEi
import Definitions.hex_03.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceDoubledEigenfunctionsLineVacuum
import Definitions.hex_eb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumEigenInertPlaceLatticeStabiliser
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumEigenvalueEqOneInertPlace
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBoxTensorLeftFixedLinearApply
import Definitions.hex_8c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMemStatement
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_DblGenV_KD_inv
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_DblGenV_KD_mul
import Theorems.hex_4a.hex_26.Thm_GlobalTheory_DblGenV_PDiag_inv
import Theorems.hex_69.hex_26.Thm_GlobalTheory_DblVacEigen_doubled_vac_eigen
import Theorems.hex_9c.hex_f2.Thm_GlobalTheory_DblVacFactor_KD_inv
import Theorems.hex_ff.hex_6e.Thm_GlobalTheory_DblVacFactor_KD_mul
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_DblVacSiegelV_eigen_eq_one_of_diag
import Theorems.hex_0f.hex_90.Thm_GlobalTheory_DblVacSiegel_eigen_eq_one_of_diag
import Theorems.hex_b3.hex_59.Thm_GlobalTheory_DblVacTransport_cols_mem
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_6f.hex_9f.Thm_GlobalTheory_VDblEig_vdbl_eigen
import Theorems.hex_49.hex_f1.Thm_P2M_GlobalTheory_VDblEig_boxFun_mem_SB__3f5494a45d97
import Theorems.hex_04.hex_02.Thm_P2M_GlobalTheory_VDblEig_star_mem_SB__41a13bbf2544
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.PairDblVac
open GlobalTheory.DblVacEigen hiding doubled_vac_eigen
open GlobalTheory.DblVacTransport (cols_mem)
open GlobalTheory.VDblEig (boxFun_mem_SB' star_mem_SB')
open GlobalTheory.DblVacSiegel hiding eigen_eq_one_of_diag
open GlobalTheory.DblGenV (KD_mul KD_inv PDiag_inv)

theorem GlobalTheory.PairDblVac.vdbl_eigen : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r₀ s₀ r₁ s₁ : ℕ),
    IsPair B M χX χW om r₀ s₀ r₁ s₁ →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → UnrAt χW w →
    ∀ (d' : Darboux (symp (cA σ) (-1 : AE F E) (incM F W.J) (incM F X.J)) (Fin n × Fin d)),
    (∀ x : Matrix (Fin n) (Fin d) (AE F E), d'.e xᵀ = M.co.e x) →
    ∀ (dd : Darboux (symp (cA σ) (-1 : AE F E) (incM F W.J) (dbl (incM F X.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d)))
      (omd : GlobalTheory.DblVac.UD σ X →* Module.End ℂ (((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ)),
    IsDblCoord (cA σ) (-1 : AE F E) (incM F W.J) (incM F X.J) d' dd →
    IsUWeilSplit (cA σ) (adeleClass F) B.ψ (-1 : AE F E) (incM F W.J) (dbl (incM F X.J)) dd χW (diagCols (Fin n)) omd →
    ∀ r : (Fin n × Fin d → AF F) → ℂ, Rest (evFin F v) (M.vac v) r →
    ∀ g ∈ GlobalTheory.DblVac.KD σ X v, ∃ μ : ℂ,
      omd g (boxFun (tens (evFin F v) (M.vac v) r) (fun x => star (tens (evFin F v) (M.vac v) r x))) =
        μ • boxFun (tens (evFin F v) (M.vac v) r) (fun x => star (tens (evFin F v) (M.vac v) r x)) := by sorry
