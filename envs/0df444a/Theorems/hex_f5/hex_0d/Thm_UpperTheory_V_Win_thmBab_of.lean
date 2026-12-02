-- Prove2me | Theorems.hex_f5.hex_0d.Thm_UpperTheory_V_Win_thmBab_of
-- name    : UpperTheory.V.Win.thmBab_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:39:23.074532+00:00
-- url     : https://prove2.me/theorems/f50df18d-1163-55cd-a676-f9ed6f9ca1bd
-- title:
--   Win: thm Bab of
-- statement:
--   The Win construction uses the thm Bab of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/ThmBabOf.lean#L11-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/ThmBabOf.lean#L11-L103

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_66.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ExistsNumberFieldIsAbFieldFinrankEqDeg
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Window
import Definitions.hex_c6.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Kmono
import Definitions.hex_10.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_PartA
import Definitions.hex_90.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_PartB
import Definitions.hex_cb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_ThmBabOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win

theorem UpperTheory.V.Win.thmBab_of :
    (∃ CK : ℝ, LemmaK CK) → FixedIn → TwoIn → ∃ K : BConst, ∀ Ct : ℝ, 1 ≤ Ct → ThmBab K Ct := by sorry
