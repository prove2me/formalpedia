-- Prove2me | Theorems.hex_f6.hex_71.Thm_GlobalTheory_SplitUnram_isUnramifiedAt_of_isSplitAt
-- name    : GlobalTheory.SplitUnram.isUnramifiedAt_of_isSplitAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:59:25.889366+00:00
-- url     : https://prove2.me/theorems/f671e9b0-eaa8-524f-9c7e-e6b01dc8c767
-- title:
--   Split Unram: is Unramified At of is Split At
-- statement:
--   The Split Unram construction uses the is Unramified At of is Split At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnramifiedAtOfIsSplitAt.lean#L9-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsUnramifiedAtOfIsSplitAt.lean#L9-L53

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_20.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnramifiedAtOfIsSplitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.SplitUnram
set_option maxHeartbeats 800000

theorem GlobalTheory.SplitUnram.isUnramifiedAt_of_isSplitAt : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L]
    (w : HeightOneSpectrum (𝓞 L)), IsSplitAt w →
    Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield L)) w.asIdeal := by sorry
