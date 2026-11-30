-- Prove2me | Theorems.hex_eb.hex_0a.Thm_MassDataMassesW_Abs_unfold_mass
-- name    : MassDataMassesW.Abs.unfold_mass
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:53:58.00602+00:00
-- url     : https://prove2.me/theorems/eb0a4662-267e-5387-9d86-95725c894789
-- title:
--   Abs: unfold mass
-- statement:
--   The Abs construction uses the unfold mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnfAbs.lean#L32-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/UnfAbs.lean#L32-L191

import Mathlib
import Definitions.hex_e8.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbs
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_b7.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnfAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise
open MassDataMassesW MassDataMassesW.Abs
variable {G Gf : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [Group Gf] [MeasurableSpace Gf] [MeasurableMul Gf]

theorem MassDataMassesW.Abs.unfold_mass {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant]
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (p : G →* Gf) (hp : Measurable p) (Γf U : Subgroup Gf)
    (himg : Γ.map p = Γf) (hinj : ∀ γ ∈ Γ, p γ = 1 → γ = 1)
    (hU : MeasurableSet (U : Set Gf)) (hfin : Formalism.L2.SG.TypedSets.MassFinite Γf U)
    (c0 : ℝ≥0∞) (hc0 : ∀ x : Gf, μ (p ⁻¹' (x • (U : Set Gf))) = c0) :
    μ 𝓕 = c0 * ENNReal.ofReal (Formalism.L2.SG.TypedSets.massCl Γf U) := by sorry
