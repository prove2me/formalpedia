-- Prove2me | Theorems.hex_f8.hex_ac.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_native_seed
-- name    : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_native_seed
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T19:30:37.682094+00:00
-- url     : https://prove2.me/theorems/f8acc5b7-a733-55f9-a753-ad9f32b76cc3
-- title:
--   A uniform tape circuit budget for seed plans on the original grid
-- statement:
--   Let $S$ be a site schedule for a paid crossing identity over a field with positive dimension and shortening parameter. Fix admissible epoch scales, a header factor and a cost multiplier $Q$. Assume $S$ fits its levels, provides leaves and supports enriched executions at all depths above its cutoff. There are uniform local size constants and an $\omega>0$ such that, for all sufficiently large $n$ and every $1\le r\le 2^{n^\omega}$, a seed plan exists at the prescribed depth, epoch count and number of copies.
--
--   The site counts fit the common word at the beginning of each epoch and after every round. For every compatible wiring, tile order, placement and initial frame of size at most two, $Q$ times the compiled tape circuit size plus the number of guess slots is strictly less than $rn^{92/100}$. The plan also satisfies the local machine size bounds.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenNativeSeed.lean#L27

import Definitions.hex_0c.hex_29.Def_BorderChosen433D03

-- OAI.Computability.BorderVNP.PackedFrozenNativeSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)


theorem eventually_native_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs scales.τ n
      let copies := TeamScales.width n scales.α
      ∃ plan : SeedPlan S n r d T copies headerFactor Q, ∃ wr : WidthRanges S (d+1) T (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine ∧ plan.TapeWithin S wr hm := by sorry

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
