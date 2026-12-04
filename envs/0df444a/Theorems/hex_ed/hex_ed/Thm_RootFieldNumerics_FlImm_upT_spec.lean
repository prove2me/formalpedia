-- Prove2me | Theorems.hex_ed.hex_ed.Thm_RootFieldNumerics_FlImm_upT_spec
-- name    : RootFieldNumerics.FlImm.upT_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:54.760488+00:00
-- url     : https://prove2.me/theorems/eded148e-0aec-58d8-8924-c369f7e5ae48
-- title:
--   Fl Imm: up T spec
-- statement:
--   The Fl Imm construction uses the up T spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L28-L46

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology Matrix
open RootFieldNumerics.FlImm
variable {N e : ℕ}

theorem RootFieldNumerics.FlImm.upT_spec {A : Matrix (Fin N) (Fin N) ℂ} (h : ∀ b, (cutRows A b).det ≠ 0) (a b : Fin N) :
    (b < a → upT A a b = 0) ∧ (a ≤ b → (A * upT A) a b = (1 : Matrix (Fin N) (Fin N) ℂ) a b) := by sorry
