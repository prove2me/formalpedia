-- Prove2me | Theorems.hex_fc.hex_18.Thm_Formalism_IndefR_flipTwoThree_side_trivial
-- name    : Formalism.IndefR.flipTwoThree.side_trivial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:11:02.589311+00:00
-- url     : https://prove2.me/theorems/fc18b181-882f-56f7-8915-f21f022252ba
-- title:
--   flip Two Three: side trivial
-- statement:
--   The flip Two Three construction uses the side trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L151-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L151-L179

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem Formalism.IndefR.flipTwoThree.side_trivial (hD : DeterminantInUnitaryOne) (hR : RatDetP) (hSp : SplitDetP) (V : HSp D) (hCV : CharDet V)
    (hU1 : SecondCharacterFact D) (f : GA D V → ℂ) (hf1 : ∀ g, ‖f g‖ = 1) (h1 : f 1 = 1)
    (hmul : ∀ g g', f (g * g') = f g * f g') (hcont : Continuous f) (hrat : ∀ γ ∈ GQ V, f γ = 1)
    (hsplit : ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → (∃ x, IsDetAt e V g x) → f g = 1) (g : GA D V) :
    f g = 1 := by sorry
