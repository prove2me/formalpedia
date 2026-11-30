-- Prove2me | Theorems.hex_e4.hex_e4.Thm_GlobalTheory_UnitVectorPerpCompare_perpLat_eq
-- name    : GlobalTheory.UnitVectorPerpCompare.perpLat_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:50:20.451362+00:00
-- url     : https://prove2.me/theorems/e4e47f3a-dbc5-4f52-9167-5f3cbf0f560b
-- title:
--   Unit Vector Perp Compare: perp Lat eq
-- statement:
--   The Unit Vector Perp Compare construction uses the perp Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerpAllIff.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerpAllIff.lean#L19-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitVectorPerpCompare
open NumberField Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.UnitVectorPerpCompare.perpLat_eq (W : HSpace E) (L : Submodule (𝓞 E) W.V) (x : W.V) :
    UnitVectorOrthogonal.perpLat W L x = L ⊓ (SelfDualLatticeComplements.perp W x).restrictScalars (𝓞 E) := by sorry
