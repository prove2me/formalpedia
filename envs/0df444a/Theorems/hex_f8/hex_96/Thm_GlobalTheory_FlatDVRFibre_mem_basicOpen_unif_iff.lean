-- Prove2me | Theorems.hex_f8.hex_96.Thm_GlobalTheory_FlatDVRFibre_mem_basicOpen_unif_iff
-- name    : GlobalTheory.FlatDVRFibre.mem_basicOpen_unif_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:30:07.942479+00:00
-- url     : https://prove2.me/theorems/f896b6c8-d8c7-5b84-b38d-623aad423a98
-- title:
--   Flat DVRFibre: mem basic Open unif iff
-- statement:
--   The Flat DVRFibre construction uses the mem basic Open unif iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSchemeSpecialFibreNonempty.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatSchemeSpecialFibreNonempty.lean#L10-L13

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_24.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSchemeSpecialFibreNonempty
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.FlatDVRFibre

theorem GlobalTheory.FlatDVRFibre.mem_basicOpen_unif_iff {O : Type} [CommRing O] {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (ϖ : O) (z : Z) :
    z ∈ Z.basicOpen (f.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ)) ↔ ϖ ∉ (f z).asIdeal := by sorry
