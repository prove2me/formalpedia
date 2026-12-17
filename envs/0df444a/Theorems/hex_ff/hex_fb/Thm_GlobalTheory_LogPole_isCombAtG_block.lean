-- Prove2me | Theorems.hex_ff.hex_fb.Thm_GlobalTheory_LogPole_isCombAtG_block
-- name    : GlobalTheory.LogPole.isCombAtG_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:02:39.532344+00:00
-- url     : https://prove2.me/theorems/fffb4124-bb83-5529-9f0a-f126482e9015
-- title:
--   Log Pole: is Comb At G block
-- statement:
--   The Log Pole construction uses the is Comb At G block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameVectorIsCombinationEigenbasisFlagSpacePoint.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameVectorIsCombinationEigenbasisFlagSpacePoint.lean#L96-L98

import Mathlib
import Definitions.hex_4f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCellOfIsFrameMat
import Definitions.hex_ed.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartFrameBaseHolds
import Definitions.hex_1b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChartFramesEigenFramesLocalRing
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationPreservedByBaseChange
import Definitions.hex_60.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImage
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorIsCombinationEigenbasisFlagSpacePoint
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open GlobalTheory GlobalTheory.LogPole
attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

theorem GlobalTheory.LogPole.isCombAtG_block : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (TF : TorFlag Xo c) (Z : Comp Xo c) (U : TF.Y.X.affineOpens) (n : ℕ) (e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n) (v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left)), IsEigBasis TF U e v → ∀ (k : TF.X.F.J) (S : Type) [CommRing S] (z : Sp S ⟶ Y₀ TF.X Z) (hU : ⊤ ≤ (z ≫ toBase TF Z) ⁻¹ᵁ U.1) (hk : ⊤ ≤ (z ≫ inc₀ TF.X Z) ⁻¹ᵁ TF.X.F.U k) (hx : (z ≫ inc₀ TF.X Z) ≫ TF.X.π = z ≫ toBase TF Z), ∃ C : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) S, ∀ (σ : E →+* ℂ) (i : Fin (Dw.mult σ)), IsCombAtG TF.Y.t (z ≫ toBase TF Z) (fun j => spMap (dualMap (ev (z ≫ toBase TF Z) U.1 hU)) ≫ v (e ⟨σ, j⟩)) (C σ i) (tv (TF.X.F.vecAt k (z ≫ inc₀ TF.X Z) hk hx σ i)).left := by sorry
