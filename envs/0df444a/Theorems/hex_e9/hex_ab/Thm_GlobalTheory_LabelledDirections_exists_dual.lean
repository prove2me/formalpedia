-- Prove2me | Theorems.hex_e9.hex_ab.Thm_GlobalTheory_LabelledDirections_exists_dual
-- name    : GlobalTheory.LabelledDirections.exists_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:12:33.281291+00:00
-- url     : https://prove2.me/theorems/e9ab092c-eead-474f-883f-d2742bd5f275
-- title:
--   Labelled Directions: exists dual
-- statement:
--   The Labelled Directions construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GeZeroOfIsIntegral.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/GeZeroOfIsIntegral.lean#L36-L53

import Mathlib
import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_d6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorMemSpanBlockOfBasis
import Definitions.hex_7b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_SaturatedBlocksSummand
import Definitions.hex_7d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_VVAlgebraMapNonnegDvr
import Definitions.hex_97.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GeZeroOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj Formalism.L2.FormalSeriesBounds NumberField
open GlobalTheory GlobalTheory.LabelledDirections

theorem GlobalTheory.LabelledDirections.exists_dual {R : Type} [CommRing R] {d m : ℕ} (w : Fin d → Fin d → R) (emb : Fin m ↪ Fin d)
    (hw : ∀ v : Fin d → R, ∃! a : Fin d → R, ∀ j, ∑ k, a k * w k j = v j) :
    ∃ W : Fin d → Fin m → R, ∀ i i', ∑ s, w (emb i) s * W s i' = if i = i' then 1 else 0 := by sorry
