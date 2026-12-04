-- Prove2me | Theorems.hex_f1.hex_02.Thm_DiscreteGroups_sglob_DzFe_hm_mul
-- name    : DiscreteGroups.sglob.DzFe.hm_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:01.56478+00:00
-- url     : https://prove2.me/theorems/f1021a06-83f2-5437-9e58-94bf67c4483b
-- title:
--   Dz Fe: hm mul
-- statement:
--   The Dz Fe construction uses the hm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L106-L119

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.hm_mul (b c : Fin (m + 1) → ZMod g) :
    (Hm b : Mt g (m + 1)) * Hm c = Hm (fun i => b i * c 0 + if i = 0 then 0 else c i) := by sorry
