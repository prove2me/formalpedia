-- Prove2me | Theorems.hex_f7.hex_a8.Thm_LateralTheory_Q_SFewOfCut_cast_dvd_of_not_dvd
-- name    : LateralTheory.Q.SFewOfCut.cast_dvd_of_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:54.921276+00:00
-- url     : https://prove2.me/theorems/f7a800ce-caa2-5388-a391-eb69fc52a7b4
-- title:
--   SFew Of Cut: cast dvd of not dvd
-- statement:
--   The SFew Of Cut construction uses the cast dvd of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L33-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SFewOfCut.lean#L33-L53

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut

theorem LateralTheory.Q.SFewOfCut.cast_dvd_of_not_dvd (l ν w : ℕ) (hl : l.Prime) (f : ℤ) (hf : ¬ (l : ℤ) ^ w ∣ f) :
    (f : ZMod (l ^ ν)) ∣ (l : ZMod (l ^ ν)) ^ w := by sorry
