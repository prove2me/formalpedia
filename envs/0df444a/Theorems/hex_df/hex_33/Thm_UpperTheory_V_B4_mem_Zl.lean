-- Prove2me | Theorems.hex_df.hex_33.Thm_UpperTheory_V_B4_mem_Zl
-- name    : UpperTheory.V.B4.mem_Zl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:14.659309+00:00
-- url     : https://prove2.me/theorems/df33e37d-c427-4670-afca-e80181693d86
-- title:
--   B4: mem Zl
-- statement:
--   The B4 construction uses the mem Zl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/CoefMapSingle.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/CoefMapSingle.lean#L31-L31

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.B4
open UpperTheory.V.Bern

theorem UpperTheory.V.B4.mem_Zl {l : ℕ} [Fact l.Prime] {x : ℚ} : x ∈ Zl l ↔ ¬ l ∣ x.den := by sorry
