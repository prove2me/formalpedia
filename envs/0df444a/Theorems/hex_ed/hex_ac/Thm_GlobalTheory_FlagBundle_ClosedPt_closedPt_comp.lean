-- Prove2me | Theorems.hex_ed.hex_ac.Thm_GlobalTheory_FlagBundle_ClosedPt_closedPt_comp
-- name    : GlobalTheory.FlagBundle.ClosedPt.closedPt_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:43:14.915505+00:00
-- url     : https://prove2.me/theorems/edac7251-d966-536e-a7de-c818f05d6dc8
-- title:
--   Closed Pt: closed Pt comp
-- statement:
--   The Closed Pt construction uses the closed Pt comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagCommonClosedPointOfGeneric.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagCommonClosedPointOfGeneric.lean#L64-L68

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundlesStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGeneric
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ClosedPt

theorem GlobalTheory.FlagBundle.ClosedPt.closedPt_comp {R : Type} [CommRing R] [IsLocalRing R] {Z : Scheme.{0}} (v : Sp R ⟶ Z) :
    (spMap (IsLocalRing.residue R) ≫ v) (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)) =
      v (IsLocalRing.closedPoint R) := by sorry
