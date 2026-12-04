-- Prove2me | Theorems.hex_f2.hex_29.Thm_DiscreteGroups_sglob_DzFe_sv_sum
-- name    : DiscreteGroups.sglob.DzFe.sv_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:36:02.216779+00:00
-- url     : https://prove2.me/theorems/f229a8c3-4475-5a33-ada3-17cc36002374
-- title:
--   Dz Fe: sv sum
-- statement:
--   The Dz Fe construction uses the sv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L65-L69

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

theorem DiscreteGroups.sglob.DzFe.sv_sum {ι : Type} (s : Finset ι) (x : Mt g (m + 1)) (f : ι → τ) :
    sv ψ₀ τ x (∑ i ∈ s, f i) = ∑ i ∈ s, sv ψ₀ τ x (f i) := by sorry
