-- Prove2me | Theorems.hex_de.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockTeleFam_succAbove_eb050c4a5fad
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockTeleFam_succAbove_eb050c4a5fad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:42.679648+00:00
-- url     : https://prove2.me/theorems/de3839aa-fd3d-5558-a6d6-0868a5d1e6fa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel block Tele Fam succ Above eb050c4a5fad: P2 M Ground Theory Heights  Heights Hilbert Samuel block Tele Fam succ Above eb050c4a5fad
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel block Tele Fam succ Above eb050c4a5fad construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel block Tele Fam succ Above eb050c4a5fad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockDefectMetricChange.lean#L103-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockDefectMetricChange.lean#L103-L120

import Mathlib
import Definitions.hex_41.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockDefectMetricChange
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_62.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMixedIntegral
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_17.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockDefectMetricChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockTeleFam_succAbove_eb050c4a5fad (A A' : HermLine ι) (D i : ℕ) (hi : i < D + 1) (k : ℕ) (hk : k = i ∨ k = i + 1) :
    blockTeleFam A A' (D + 1) k ∘ (⟨i, hi⟩ : Fin (D + 1)).succAbove = blockTeleFam A A' D i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«blockTeleFam_succAbove» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_blockTeleFam_succAbove_eb050c4a5fad
