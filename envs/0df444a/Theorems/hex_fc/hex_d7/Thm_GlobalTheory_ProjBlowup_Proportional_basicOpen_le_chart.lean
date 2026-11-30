-- Prove2me | Theorems.hex_fc.hex_d7.Thm_GlobalTheory_ProjBlowup_Proportional_basicOpen_le_chart
-- name    : GlobalTheory.ProjBlowup.Proportional.basicOpen_le_chart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:34.4688+00:00
-- url     : https://prove2.me/theorems/fcd7ed9e-d10a-46a8-bcc8-9bb3c1c74f97
-- title:
--   Proportional: basic Open le chart
-- statement:
--   The Proportional construction uses the basic Open le chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfProportionalToGeneratingSections.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfProportionalToGeneratingSections.lean#L8-L20

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfProportionalToGeneratingSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjBlowup GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.ProjBlowup

theorem GlobalTheory.ProjBlowup.Proportional.basicOpen_le_chart {R : Type} [CommRing R] {X W : Scheme.{0}} {L : LB X} {m : ℕ}
    {σ : Fin (m + 1) → L.Sec} {g : W ⟶ X} {ψ : W ⟶ PSpace R m} (h : Proportional σ g ψ)
    (A : W.Opens) (k : L.ι) (hk : A ≤ g ⁻¹ᵁ L.U k) (i : Fin (m + 1)) :
    W.basicOpen ((g.appLE (L.U k) A hk).hom ((σ i).f k)) ≤ ψ ⁻¹ᵁ chart R m i := by sorry
