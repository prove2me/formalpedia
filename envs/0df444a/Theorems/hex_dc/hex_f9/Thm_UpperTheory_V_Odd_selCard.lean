-- Prove2me | Theorems.hex_dc.hex_f9.Thm_UpperTheory_V_Odd_selCard
-- name    : UpperTheory.V.Odd.selCard
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:28:37.153148+00:00
-- url     : https://prove2.me/theorems/dcf94e28-9e7e-55d8-ab29-b50338ce0132
-- title:
--   Odd: sel Card
-- statement:
--   The Odd construction uses the sel Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/SelCard.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/SelCard.lean#L31-L57

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_08.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardSel
import Definitions.hex_ed.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardSUnit
import Definitions.hex_51.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_CardAbove
import Definitions.hex_07.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_SelCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.selCard :
    ∀ (E : Type) [Field E] [NumberField E] (l : ℕ) [Fact l.Prime], Finite (SelK (Above E l) l ⧸ (powK E l).subgroupOf (SelK (Above E l) l)) ∧ Nat.card (SelK (Above E l) l ⧸ (powK E l).subgroupOf (SelK (Above E l) l)) ≤ l ^ (2 * Module.finrank ℚ E) * classNumber E := by sorry
