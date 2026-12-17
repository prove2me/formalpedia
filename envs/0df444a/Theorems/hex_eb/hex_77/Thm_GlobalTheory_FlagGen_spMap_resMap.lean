-- Prove2me | Theorems.hex_eb.hex_77.Thm_GlobalTheory_FlagGen_spMap_resMap
-- name    : GlobalTheory.FlagGen.spMap_resMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:03:41.650851+00:00
-- url     : https://prove2.me/theorems/eb77ba30-068d-5be6-ba08-da4520213d18
-- title:
--   Flag Gen: sp Map res Map
-- statement:
--   The Flag Gen construction uses the sp Map res Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpMapResMap.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpMapResMap.lean#L14-L15

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagGen

theorem GlobalTheory.FlagGen.spMap_resMap {A : Type} [CommRing A] (x : Sp A) : spMap (resMap x) = (Sp A).fromSpecResidueField x := by sorry
