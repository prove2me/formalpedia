-- Prove2me | Theorems.hex_e0.hex_df.Thm_GroundTheory_Global_ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_stabilizer_le
-- name    : GroundTheory.Global.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_stabilizer_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:03:04.236695+00:00
-- url     : https://prove2.me/theorems/e0dfcb7f-566d-47a6-9f1a-7d701b73bb1d
-- title:
--   Global: ramification Idx eq one and inertia Deg eq one of stabilizer le
-- statement:
--   The Global construction uses the ramification Idx eq one and inertia Deg eq one of stabilizer le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Decomposition.lean#L33-L55

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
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
open IsDedekindDomain NumberField Filter Module AdeleBaseChange SemiLocal IntermediateField
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_stabilizer_le (H : Subgroup Gal(L/K))
    (v : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 (fixedField H)))
    (w : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver w'.asIdeal]
    (hD : MulAction.stabilizer Gal(L/K) w.asIdeal ≤ H) :
    w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by sorry
