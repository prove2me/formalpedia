-- Prove2me | Theorems.hex_db.hex_78.Thm_GlobalTheory_ThK_LiftUnit_smooth_of_der
-- name    : GlobalTheory.ThK.LiftUnit.smooth_of_der
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:46.302421+00:00
-- url     : https://prove2.me/theorems/db789084-91d6-5b21-ad96-bd6b60042062
-- title:
--   Lift Unit: smooth of der
-- statement:
--   The Lift Unit construction uses the smooth of der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffListProdMat.lean#L39-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffListProdMat.lean#L39-L190

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_78.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelic
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosure
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugate
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_81.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffListProdMat
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftUnit
open GlobalTheory.SiegelSet GlobalTheory.UAut
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.ThK.LiftUnit.smooth_of_der {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (hcm : IsCMExt F E σ) {n : ℕ} (J' : Matrix (Fin n) (Fin n) E) {κ : Type} (S₀ : Submodule ℂ (κ → ℂ))
    (FF : (κ → ℂ) → GAd σ J' → ℂ) (hcont : ∀ Ψ ∈ S₀, Continuous (FF Ψ))
    (hsum : ∀ {ι : Type} (s : Finset ι) (a : ι → ℝ) (Ψ : ι → κ → ℂ), (∀ i ∈ s, Ψ i ∈ S₀) → ∀ x,
      FF (∑ i ∈ s, (a i : ℂ) • Ψ i) x = ∑ i ∈ s, (a i : ℂ) * FF (Ψ i) x)
    (hder : ∀ (w : InfinitePlace F) (τ : EmbOver E w), ∃ D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Module.End ℂ (κ → ℂ),
      (∀ Z, ∀ Φ ∈ S₀, D Z Φ ∈ S₀) ∧ ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ → GAd σ J'), Continuous γ → (∀ s t, γ (s + t) = γ s * γ t) →
        (∀ t, embArch σ J' w (projArch σ J' w (γ t)) = γ t) →
        (∀ t, GlobalTheory.Orb.archMat σ J' τ (projArch σ J' w (γ t)) = NormedSpace.exp (t • Z)) →
        ∀ Φ ∈ S₀, ∀ x, HasDerivAt (fun s : ℝ => FF Φ (x * γ s)) (FF (D Z Φ) x) 0)
    {Φ : κ → ℂ} (hΦ : Φ ∈ S₀) :
    (∀ (k : ℕ) (γ : Fin k → ℝ → GAd σ J'), (∀ i, IsRealLine σ J' (γ i)) → ∀ g,
      ContDiff ℝ ∞ fun t : Fin k → ℝ => FF Φ (g * (List.ofFn fun i => γ i (t i)).prod)) ∧
    ∀ l : List (ℝ → GAd σ J'), (∀ γ ∈ l, IsRealLine σ J' γ) → ∃ Ψ ∈ S₀, l.foldr lineDer (FF Φ) = FF Ψ := by sorry
