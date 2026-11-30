-- Prove2me | Theorems.hex_db.hex_e9.Thm_GroundTheory_Global_isLocallyConstant_finiteAdelicChar_mul
-- name    : GroundTheory.Global.isLocallyConstant_finiteAdelicChar_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:36.724211+00:00
-- url     : https://prove2.me/theorems/dbe91d23-9dfb-4247-a87b-d0ea38a16614
-- title:
--   Global: is Locally Constant finite Adelic Char mul
-- statement:
--   The Global construction uses the is Locally Constant finite Adelic Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L283-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L283-L291

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.isLocallyConstant_finiteAdelicChar_mul (a : 𝔸ᶠ[K]) :
    IsLocallyConstant fun y : 𝔸ᶠ[K] ↦ (finiteAdelicChar K (a * y) : ℂ) := by sorry
