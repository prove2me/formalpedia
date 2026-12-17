-- Prove2me | Theorems.hex_e8.hex_aa.Thm_GlobalTheory_HodgeLocGeo_RootModel_hodge_root_norm_model
-- name    : GlobalTheory.HodgeLocGeo.RootModel.hodge_root_norm_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:18:09.045552+00:00
-- url     : https://prove2.me/theorems/e8aa947a-ebe4-5e41-940e-c449cd869a1e
-- title:
--   Root Model: hodge root norm model
-- statement:
--   The Root Model construction uses the hodge root norm model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericUnitEquationChart.lean#L59-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericUnitEquationChart.lean#L59-L173

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Definitions.hex_d7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartAffineNeighbourhoodStatement
import Definitions.hex_a7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameChartOffBoundaryStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameChartOffBoundarySecond
import Definitions.hex_93.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericUnitEquationChart
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TrueGeo_ExtConj_pts
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Mean4O GlobalTheory.Mean4 ReciprocityTheory.AnForm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory GlobalTheory.CxPts
open GlobalTheory GlobalTheory.HodgeLocGeo GlobalTheory.HodgeLocGeo.RootModel
open GlobalTheory.GradedNorm

theorem GlobalTheory.HodgeLocGeo.RootModel.hodge_root_norm_model : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (Φ : s.Flag)
    (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (e : ℕ) (c' : AlgChart (Φ.C k).Y.str σ e) (p0 : (Φ.C k).Y.pts σ),
    p0 ∈ c'.finChart.source → (Φ.C k).π (under p0) ∉ genBd s.T.Z →
    ∃ (t : ∀ τ : D.host.E →+* ℂ, Fin (S.Dw.mult τ) → (Φ.C k).Y.Fnˣ) (U : (Φ.C k).Y.X.Opens)
      (Zm : D.what₂.Tau → (Fin e → ℂ) → Matrix (Fin j) (Fin (N - j)) ℂ)
      (GW : D.what₂.Tau → (Fin e → ℂ) → Matrix (Fin j) (Fin j) ℂ)
      (GΩ : D.what₂.Tau → (Fin e → ℂ) → Matrix (Fin (N - j)) (Fin (N - j)) ℂ) (cW cΩ : D.what₂.Tau → ℝ),
      under p0 ∈ U ∧ (∀ y' ∈ U, ∀ τ i, ((Φ.C k).gr τ i).IsEqn y' (t τ i)) ∧ (∀ τ, 0 < cW τ) ∧ (∀ τ, 0 < cΩ τ) ∧
      ∀ᶠ v in 𝓝 (c'.finChart p0), (∀ τ a b, AnalyticAt ℂ (fun w => Zm τ w a b) v) ∧
        (∀ τ a b, AnalyticAt ℂ (fun w => GW τ w a b) v) ∧ (∀ τ a b, AnalyticAt ℂ (fun w => GΩ τ w a b) v) ∧
        (∀ τ, (1 - (Zm τ v)ᴴ * Zm τ v).PosDef) ∧ (∀ τ, IsUnit (GW τ v).det) ∧ (∀ τ, IsUnit (GΩ τ v).det) ∧
        ∀ r : DV.Rt D.what₂.Tau N, (metsOf x Φ k none σ (rootEx S.Dw (DV.tauEmb D r.1) r.2)).h
            (prodPow t (rootEx S.Dw (DV.tauEmb D r.1) r.2)) (c'.finChart.symm v) =
          rootNorm N j (cW r.1) (cΩ r.1) (GW r.1 v) (GΩ r.1 v) (Zm r.1 v) r.2 := by sorry
