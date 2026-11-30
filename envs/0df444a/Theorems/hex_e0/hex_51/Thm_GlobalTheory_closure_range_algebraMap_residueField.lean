-- Prove2me | Theorems.hex_e0.hex_51.Thm_GlobalTheory_closure_range_algebraMap_residueField
-- name    : GlobalTheory.closure_range_algebraMap_residueField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:31.855747+00:00
-- url     : https://prove2.me/theorems/e0513710-2f52-4aad-8e6d-d583a24d9bdc
-- title:
--   Global Theory: closure range algebra Map residue Field
-- statement:
--   The Global Theory construction uses the closure range algebra Map residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldGeneratedSpec.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueFieldGeneratedSpec.lean#L8-L24

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_e8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.closure_range_algebraMap_residueField {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime] :
    Subfield.closure (Set.range (algebraMap A p.ResidueField)) = ⊤ := by sorry
