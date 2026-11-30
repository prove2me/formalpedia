-- Prove2me | Theorems.hex_de.hex_57.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_orbitRep_orbitRep_e09b0396eb79
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_orbitRep_orbitRep_e09b0396eb79
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:24.532754+00:00
-- url     : https://prove2.me/theorems/de571ee1-a466-5655-8c1e-8d636ee36b72
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly orbit Rep orbit Rep e09b0396eb79: P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly orbit Rep orbit Rep e09b0396eb79
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly orbit Rep orbit Rep e09b0396eb79 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Om NPoly orbit Rep orbit Rep e09b0396eb79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPoly.lean#L57-L59

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_orbitRep_orbitRep_e09b0396eb79 (z : (Σ k, ι k) → ℂ) : orbitRep (orbitRep z) = orbitRep z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OmNPoly».«orbitRep_orbitRep» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_orbitRep_orbitRep_e09b0396eb79
