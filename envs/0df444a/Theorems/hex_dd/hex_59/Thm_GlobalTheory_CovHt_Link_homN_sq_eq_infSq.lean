-- Prove2me | Theorems.hex_dd.hex_59.Thm_GlobalTheory_CovHt_Link_homN_sq_eq_infSq
-- name    : GlobalTheory.CovHt.Link.homN_sq_eq_infSq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T21:57:09.417166+00:00
-- url     : https://prove2.me/theorems/dd599598-20ac-5fa8-b177-ef765b86ee96
-- title:
--   Link: hom N sq eq inf Sq
-- statement:
--   The Link construction uses the hom N sq eq inf Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSq.lean#L139-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomNormSqEqInfiniteSq.lean#L139-L173

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphismOrthogonalPointStatement
import Definitions.hex_fe.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelationStatement
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPnHodgeLwEq
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDet
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_8f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSq
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open CategoryTheory AlgebraicGeometry GlobalTheory.ShFam.DeKeyTrue GlobalTheory.TrueGeo GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.Toroidal Formalism.L2.Geo

theorem GlobalTheory.CovHt.Link.homN_sq_eq_infSq : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (x : ToroidalCompactificationData s) (k : s.Comp) (Z : Comp s.Xo κ.c), Over Φ k Z → ∀ (la : AllWt.Weight S.Dw), ∀ g ∈ cuspOn (unf s) Z (wtOf S.Dw la 0), ∀ σ : κ.c.F →+* ℂ, GoodEmb κ.c σ → ∀ z ∈ framesOn (unf s σ) Z, ∃ (σ' : D.what₂.LL →+* ℂ) (y : Pts (Φ.C k).Y σ'), y ∈ offBd Φ k σ' ∧ homN (unf s σ) (xiR D) (wtOf S.Dw la 0) g z ^ 2 = infSq Φ k x la σ' ((Φ.C k).val g) y := by sorry
