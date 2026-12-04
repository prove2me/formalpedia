-- Prove2me | Theorems.hex_ff.hex_c2.Thm_UpperTheory_V_Af_KLev_le_of_dvd
-- name    : UpperTheory.V.Af.KLev_le_of_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:08:57.603999+00:00
-- url     : https://prove2.me/theorems/ffc2c5a9-5b8c-50a7-842b-faf5ac858ce4
-- title:
--   Af: KLev le of dvd
-- statement:
--   The Af construction uses the KLev le of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L50-L56

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}

theorem UpperTheory.V.Af.KLev_le_of_dvd (h : M ∣ N) : KLev F n N ≤ KLev F n M := by sorry
