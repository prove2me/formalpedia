-- Prove2me | Theorems.hex_f7.hex_0b.Thm_PositivityTheory_Xgn_ValuationOrder_genMap_spec
-- name    : PositivityTheory.Xgn.ValuationOrder.genMap_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:02:04.849614+00:00
-- url     : https://prove2.me/theorems/f70b143f-2145-5236-af43-ed8f6fe57910
-- title:
--   Valuation Order: gen Map spec
-- statement:
--   The Valuation Order construction uses the gen Map spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L25-L33

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem PositivityTheory.Xgn.ValuationOrder.genMap_spec {p q : X} (hp : genPt ξ ⤳ p) (hpq : p ⤳ q) (s : X.presheaf.stalk q) :
    genMap ξ ⟨p, hp⟩ ((X.presheaf.stalkSpecializes hpq).hom s) = genMap ξ ⟨q, hp.trans hpq⟩ s := by sorry
