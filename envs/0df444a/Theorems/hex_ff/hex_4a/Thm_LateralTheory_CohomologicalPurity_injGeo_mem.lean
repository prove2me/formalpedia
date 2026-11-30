-- Prove2me | Theorems.hex_ff.hex_4a.Thm_LateralTheory_CohomologicalPurity_injGeo_mem
-- name    : LateralTheory.CohomologicalPurity.injGeo_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:33.034884+00:00
-- url     : https://prove2.me/theorems/ff4ae453-a130-5177-aaf5-e2a7d6b4a32a
-- title:
--   Cohomological Purity: inj Geo mem
-- statement:
--   The Cohomological Purity construction uses the inj Geo mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L33-L39

import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.injGeo_mem {X' X Z : Scheme.{0}} (f : X' ⟶ X) (ι' : Z ⟶ X') (ι : Z ⟶ X)
    (hp : IsPullback ι' (𝟙 Z) f ι) (q : ↑(pullback f f))
    (hq : (pullback.fst f f ≫ f) q ∈ Set.range ι) : q ∈ Set.range (pullback.diagonal f) := by sorry
