-- Prove2me | Theorems.hex_f5.hex_ea.Thm_LateralTheory_CohomologicalPurity_off_span_map
-- name    : LateralTheory.CohomologicalPurity.off_span_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:19.746193+00:00
-- url     : https://prove2.me/theorems/f5ea696a-8701-5910-855d-11d7cc7d5dde
-- title:
--   Cohomological Purity: off span map
-- statement:
--   The Cohomological Purity construction uses the off span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L154-L157

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.off_span_map {R S : CommRingCat.{0}} (ψ : R ⟶ S) (f : R) :
    off S ((Ideal.span {f}).map ψ.hom) = PrimeSpectrum.basicOpen (ψ.hom f) := by sorry
