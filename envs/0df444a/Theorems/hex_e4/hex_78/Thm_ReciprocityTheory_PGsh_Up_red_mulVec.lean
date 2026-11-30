-- Prove2me | Theorems.hex_e4.hex_78.Thm_ReciprocityTheory_PGsh_Up_red_mulVec
-- name    : ReciprocityTheory.PGsh.Up.red_mulVec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:36:47.633008+00:00
-- url     : https://prove2.me/theorems/e478801b-6c18-4a70-8e33-9cd8bd299ed7
-- title:
--   Up: red mul Vec
-- statement:
--   The Up construction uses the red mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsReductionOfCoordinateCombination.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsReductionOfCoordinateCombination.lean#L21-L24

import Definitions.hex_15.hex_c4.Def_ReciprocityTheory_DualLattices_EmbeddingSeparatingGroupStatement
import Definitions.hex_71.hex_d0.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLengthOfLengthEigenLengthProduct
import Definitions.hex_38.hex_39.Def_ReciprocityTheory_DualLattices_ExistsReductionOfCoordinateCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R}

theorem ReciprocityTheory.PGsh.Up.red_mulVec (H : HodgeTateDatum p g v R O σ cp) (a : O) (t : TT p g) :
    red p g (H.ρ a *ᵥ t) = nbAct H a (red p g t) := by sorry
