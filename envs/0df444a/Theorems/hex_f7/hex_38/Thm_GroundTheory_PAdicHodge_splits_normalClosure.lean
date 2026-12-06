-- Prove2me | Theorems.hex_f7.hex_38.Thm_GroundTheory_PAdicHodge_splits_normalClosure
-- name    : GroundTheory.PAdicHodge.splits_normalClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:29.816395+00:00
-- url     : https://prove2.me/theorems/f738a8d1-0af7-518b-ab5a-9cf6718ee456
-- title:
--   PAdic Hodge: splits normal Closure
-- statement:
--   The PAdic Hodge construction uses the splits normal Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorK.lean#L52-L60

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

theorem GroundTheory.PAdicHodge.splits_normalClosure (x : K) :
    ((minpoly (maxUnramified p K) x).map
      (algebraMap (maxUnramified p K) (IntermediateField.normalClosure (maxUnramified p K) K (PadicAlgCl p)))).Splits := by sorry
