-- Prove2me | Theorems.hex_f3.hex_23.Thm_GroundTheory_Global_eq_of_continuousAt_of_eventually
-- name    : GroundTheory.Global.eq_of_continuousAt_of_eventually
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:50.722113+00:00
-- url     : https://prove2.me/theorems/f32348d1-1b1a-56d5-810a-df3247e15d88
-- title:
--   Global: eq of continuous At of eventually
-- statement:
--   The Global construction uses the eq of continuous At of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L29-L38

import Mathlib
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Asymptotics
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.eq_of_continuousAt_of_eventually {f₁ f₂ : ℂ → ℂ} {p : ℂ} (h₁ : ContinuousAt f₁ p)
    (h₂ : ContinuousAt f₂ p) (h : ∀ᶠ s in 𝓝 p, p.re < s.re → f₁ s = f₂ s) : f₁ p = f₂ p := by sorry
