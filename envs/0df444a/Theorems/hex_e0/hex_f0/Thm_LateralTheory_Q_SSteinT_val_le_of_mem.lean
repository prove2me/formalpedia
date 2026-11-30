-- Prove2me | Theorems.hex_e0.hex_f0.Thm_LateralTheory_Q_SSteinT_val_le_of_mem
-- name    : LateralTheory.Q.SSteinT.val_le_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:57.59839+00:00
-- url     : https://prove2.me/theorems/e0f0c070-11e6-55ec-acc8-7bdd4d021f3d
-- title:
--   SStein T: val le of mem
-- statement:
--   The SStein T construction uses the val le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SSteinTPf.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SSteinTPf.lean#L34-L39

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain FractionalIdeal Matrix
open scoped nonZeroDivisors
open LateralTheory LateralTheory.Q LateralTheory.Q.SSteinT
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

theorem LateralTheory.Q.SSteinT.val_le_of_mem (P : HeightOneSpectrum R) {I : FractionalIdeal R⁰ K} {x : K} (hx : x ∈ I) :
    P.valuation K x ≤ WithZero.exp (-count K P I) := by sorry
