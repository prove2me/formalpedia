-- Prove2me | Theorems.hex_fb.hex_08.Thm_GlobalTheory_MomT_IdxBound_mem_of_locP
-- name    : GlobalTheory.MomT.IdxBound.mem_of_locP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:19:18.221478+00:00
-- url     : https://prove2.me/theorems/fb08ab9b-c5d3-5ee1-9389-8b05f4f9a142
-- title:
--   Idx Bound: mem of loc P
-- statement:
--   The Idx Bound construction uses the mem of loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexPerDvd.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexPerDvd.lean#L10-L19

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.IdxBound
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}

theorem GlobalTheory.MomT.IdxBound.mem_of_locP {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (M : Submodule (𝓞 E) W) (x : W)
    (h : ∀ Q : HeightOneSpectrum (𝓞 E), x ∈ localization₂ Q.asIdeal M) : x ∈ M := by sorry
