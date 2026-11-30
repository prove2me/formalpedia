-- Prove2me | Theorems.hex_dd.hex_52.Thm_PositivityTheory_ThKF_L2_integrableOn_mul
-- name    : PositivityTheory.ThKF.L2.integrableOn_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:59:15.269139+00:00
-- url     : https://prove2.me/theorems/dd529d46-3dc7-4487-989d-35b87176f39a
-- title:
--   L2: integrable On mul
-- statement:
--   The L2 construction uses the integrable On mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/IntegrableOnRight.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/IntegrableOnRight.lean#L33-L39

import Mathlib
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.L2
open MeasureTheory
open scoped ComplexConjugate Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {𝓕 : Set G}
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [Countable Γ] [IsTopologicalGroup G] [Group G]

theorem PositivityTheory.ThKF.L2.integrableOn_mul {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g)
    (f2 : IntegrableOn (fun x => ‖f x‖ ^ 2) 𝓕 μ) (g2 : IntegrableOn (fun x => ‖g x‖ ^ 2) 𝓕 μ) :
    IntegrableOn (fun x => conj (f x) * g x) 𝓕 μ := by sorry
