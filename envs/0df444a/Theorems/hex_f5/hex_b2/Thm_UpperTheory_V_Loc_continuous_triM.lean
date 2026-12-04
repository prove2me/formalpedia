-- Prove2me | Theorems.hex_f5.hex_b2.Thm_UpperTheory_V_Loc_continuous_triM
-- name    : UpperTheory.V.Loc.continuous_triM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:16.239186+00:00
-- url     : https://prove2.me/theorems/f5b2b093-160e-5e56-8fc3-ffd9646e15d7
-- title:
--   Loc: continuous tri M
-- statement:
--   The Loc construction uses the continuous tri M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L159-L166

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

theorem UpperTheory.V.Loc.continuous_triM {X : Type} [TopologicalSpace X] {t : X → Fin 3 → Bˣ} {x y z : X → B}
    (ht : ∀ i, Continuous fun g => (t g i : B)) (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous fun g => triM (t g) (x g) (y g) (z g) := by sorry
