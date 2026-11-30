-- Prove2me | Theorems.hex_e4.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:51.989252+00:00
-- url     : https://prove2.me/theorems/e45ac88c-eefe-508b-ab06-0cba4ef3e35e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gens eq a5403f41f6d5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gens eq a5403f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gens eq a5403f41f6d5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization span graph Gens eq a5403f41f6d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L153-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsSumEqOneOfMulEqOne.lean#L153-L180

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) :
    Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range fun b => x i ^ (-n) * s b) =
      Q.sub (Kleiman.singleChart hi) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«span_graphGens_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5
