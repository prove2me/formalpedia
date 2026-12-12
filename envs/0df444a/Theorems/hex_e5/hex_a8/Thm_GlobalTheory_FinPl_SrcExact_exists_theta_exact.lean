-- Prove2me | Theorems.hex_e5.hex_a8.Thm_GlobalTheory_FinPl_SrcExact_exists_theta_exact
-- name    : GlobalTheory.FinPl.SrcExact.exists_theta_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:12:07.951233+00:00
-- url     : https://prove2.me/theorems/e5a8eda5-77a2-524f-a812-e349146541e7
-- title:
--   Src Exact: exists theta exact
-- statement:
--   The Src Exact construction uses the exists theta exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedPlaceSourceConstantProof.lean#L131-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedPlaceSourceConstantProof.lean#L131-L179

import Mathlib
import Definitions.hex_76.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleUnif
import Definitions.hex_b2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelSplitPlaceCharacterEquivarianceStatement
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SourceLiftAtGluedPlaceProof
import Definitions.hex_4b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearEquivariantOrthogonalSummandLift
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_80.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedPlaceSourceConstantProof
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SrcExact
open GlobalTheory.FinPl GlobalTheory.FinPl.SrcGl GlobalTheory.FinPl.SrcTheta

theorem GlobalTheory.FinPl.SrcExact.exists_theta_exact {D : D7} (hLin : LinExact D) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (p : SplitPt D k) (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (q : Unif k) (ψ : AddChar (AF D.host.F) ℂ) (S A L T : HSp D) (o : OrthDec S A L)
    (hA : CoCpt A) (vA : Vol A) (χS χT : (AE D)ˣ →* Circle) (om : Om S T) (hW : IsWeilDatumO ψ S T χS χT om)
    (α : Frame p A n') (α₀ : Frame p S (n' ⊕ Fin 1)) (β : Frame p T n) {ζ : Fin L.rank → D.host.E}
    (hsum : IsSumFrame o ζ α α₀) :
    ∃ lS : kˣ →* ℂˣ, (CharUnramAt D χT p.v → IsUnram lS) ∧
      (lS q.unit : ℂ) = (((resCard k : ℝ) ^ (-(T.rank : ℝ) / 2) : ℝ) : ℂ) * chrPow χT (p.idele q.unit) (-1) ∧
      ∀ (LS : Lat S) (LT : Lat T) (f₀ : WO S T → ℂ), IsSelfDualC S LS → IsSelfDualC T LT → Vac ψ S T LS LT (· = p.v) f₀ →
        ∃ θ : CA A →ₗ[ℂ] (Matrix n (n' ⊕ Fin 1) k → ℂ) →ₗ[ℂ] (GA D T → WO L T → ℂ),
          (∀ (v : CA A) (Φ : Matrix n (n' ⊕ Fin 1) k → ℂ) (f : WO S T → ℂ), Over ψ α₀ β LS LT f₀ Φ f →
            θ v Φ = liftA o om vA v f) ∧
          ∀ (g : GL n' k) (v : CA A) (Φ : Matrix n (n' ⊕ Fin 1) k → ℂ), Φ ∈ SB (Matrix n (n' ⊕ Fin 1) k) →
            θ (caRep α g v) (fun x => Φ (x * (blk g).val)) =
              ((lS (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)⁻¹ • θ v Φ := by sorry
