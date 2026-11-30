-- Prove2me | Theorems.hex_fa.hex_fc.Thm_PI_FlagFrameDeterminants_inf_xa_eq
-- name    : PI.FlagFrameDeterminants.inf_xa_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:40.38493+00:00
-- url     : https://prove2.me/theorems/fafc6191-310f-57c6-81a5-ee609db84e45
-- title:
--   Flag Frame Determinants: inf xa eq
-- statement:
--   The Flag Frame Determinants construction uses the inf xa eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameB.lean#L57-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameB.lean#L57-L90

import Mathlib
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}

theorem PI.FlagFrameDeterminants.inf_xa_eq (F : FlagG S r T) (Λ : Submodule (𝓞 E) S.V)
    (𝔞 : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (hX : Λ ⊓ toO S F.X = Submodule.span (𝓞 E) {y | ∃ (a : Fin r) (x : E), x ∈ 𝔞 a ∧ y = x • F.e a})
    {j : ℕ} (hj : j ≤ r) :
    Λ ⊓ toO S (F.Xa j) = pseudoSpan (fun a : Fin j => 𝔞 (Fin.castLE hj a)) (fun a => F.e (Fin.castLE hj a)) := by sorry
