-- Prove2me | Theorems.hex_f0.hex_73.Thm_Formalism_MainNotions_G_LatticeSystems_lb_col
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:24:40.331051+00:00
-- url     : https://prove2.me/theorems/f073ab97-27c5-452e-8f5f-b465343fc927
-- title:
--   Lattice Systems: lb col
-- statement:
--   The Lattice Systems construction uses the lb col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1848-L1864
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1848-L1864

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.lb_col {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ} (M : Matrix (Fin k) (Fin k) Kf)
    (d : Fin k → Kf) (o : Fin k → O) (a : O) (h : ∀ j, algebraMap O Kf a * d j = algebraMap O Kf (o j)) :
    ∀ x ∈ colSpan O (M * Matrix.diagonal d), a • x ∈ colSpan O M := by sorry
