-- Prove2me | Theorems.hex_e2.hex_88.Thm_GroundTheory_Automorphic_Sobolev_comp_rev_rev
-- name    : GroundTheory.Automorphic.Sobolev.comp_rev_rev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:39.002458+00:00
-- url     : https://prove2.me/theorems/e288c8ba-6404-4dfb-b050-e377a078ffe3
-- title:
--   Sobolev: comp rev rev
-- statement:
--   The Sobolev construction uses the comp rev rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L130-L131

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.comp_rev_rev {X : Type*} {k : ℕ} (w : Fin k → X) : (w ∘ Fin.rev) ∘ Fin.rev = w := by sorry
