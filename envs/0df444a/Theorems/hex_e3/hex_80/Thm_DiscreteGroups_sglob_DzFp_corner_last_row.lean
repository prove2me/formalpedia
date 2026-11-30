-- Prove2me | Theorems.hex_e3.hex_80.Thm_DiscreteGroups_sglob_DzFp_corner_last_row
-- name    : DiscreteGroups.sglob.DzFp.corner_last_row
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:27.374008+00:00
-- url     : https://prove2.me/theorems/e380c708-dfc3-5f21-bd49-0b5f6ffa2d14
-- title:
--   Dz Fp: corner last row
-- statement:
--   The Dz Fp construction uses the corner last row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L60-L65

import Mathlib
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem DiscreteGroups.sglob.DzFp.corner_last_row {m : ℕ} (b : GL (Fin m) k) (c : Fin (m + 1)) :
    (corner b : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) c =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) c := by sorry
