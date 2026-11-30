-- Prove2me | Theorems.hex_f1.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_area_of_basis
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.area_of_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:20:56.38168+00:00
-- url     : https://prove2.me/theorems/f19cc312-cb46-58f3-8458-54585756a637
-- title:
--   CS: area of basis
-- statement:
--   The CS construction uses the area of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L410-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L410-L425

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Polynomial

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.area_of_basis (Λ : AddSubgroup ℂ) {w1 w2 : ℂ} (h1 : w1 ∈ Λ) (h2 : w2 ∈ Λ)
    (hb : ∀ w ∈ Λ, ∃ m n : ℤ, w = (m : ℂ) * w1 + (n : ℂ) * w2)
    (hD : (starRingEnd ℂ w1 * w2).im ≠ 0) :
    area Λ = |(starRingEnd ℂ w1 * w2).im| := by sorry
