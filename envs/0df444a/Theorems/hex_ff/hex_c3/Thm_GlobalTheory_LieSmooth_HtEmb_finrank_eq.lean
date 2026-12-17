-- Prove2me | Theorems.hex_ff.hex_c3.Thm_GlobalTheory_LieSmooth_HtEmb_finrank_eq
-- name    : GlobalTheory.LieSmooth.HtEmb.finrank_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:04.460021+00:00
-- url     : https://prove2.me/theorems/ffc35bca-75c1-5fbd-bc25-d8bc4989fb91
-- title:
--   Ht Emb: finrank eq
-- statement:
--   The Ht Emb construction uses the finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBelowPointDecomposition.lean#L55-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBelowPointDecomposition.lean#L55-L80

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBelowPointDecomposition
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_HermTools_IsExtension_finrank_eq
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq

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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open GlobalTheory GlobalTheory.LieSmooth GlobalTheory.LieSmooth.HtEmb
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {K : Type} [Field K] [NumberField K] {φ : F →+* K}
  (p : Sp K ⟶ Y.X) (hp : p ≫ Y.str = spMap φ)
include hp

theorem GlobalTheory.LieSmooth.HtEmb.finrank_eq : (Module.finrank ℚ K : ℝ) = Module.finrank ℚ F *
    (p.residueDegree (IsLocalRing.closedPoint K) * Nat.card {y : AlgPt Y // below y.1 = below p}) := by sorry
