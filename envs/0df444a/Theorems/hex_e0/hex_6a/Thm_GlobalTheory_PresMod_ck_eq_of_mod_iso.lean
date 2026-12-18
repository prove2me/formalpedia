-- Prove2me | Theorems.hex_e0.hex_6a.Thm_GlobalTheory_PresMod_ck_eq_of_mod_iso
-- name    : GlobalTheory.PresMod.ck_eq_of_mod_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:33:44.928388+00:00
-- url     : https://prove2.me/theorems/e06a15ab-3300-534c-8389-5faff8afb83d
-- title:
--   Pres Mod: ck eq of mod iso
-- statement:
--   The Pres Mod construction uses the ck eq of mod iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkPresentationInvariant.lean#L85-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkPresentationInvariant.lean#L85-L151

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationShortExactCompatStatement
import Definitions.hex_40.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMonoStatement
import Definitions.hex_1e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationCkVanishesStatement
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_cc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariant
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresMod
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O}

theorem GlobalTheory.PresMod.ck_eq_of_mod_iso (hB : GlobalTheory.IsNormalScheme B.X) (P P' : Pres B) (e : P.mod ≅ P'.mod) (k : ℕ) :
    P.ck p k = P'.ck p k := by sorry
