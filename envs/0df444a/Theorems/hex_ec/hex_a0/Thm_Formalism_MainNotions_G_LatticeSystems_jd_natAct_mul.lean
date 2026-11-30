-- Prove2me | Theorems.hex_ec.hex_a0.Thm_Formalism_MainNotions_G_LatticeSystems_jd_natAct_mul
-- name    : Formalism.MainNotions.G.LatticeSystems.jd_natAct_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:33.899044+00:00
-- url     : https://prove2.me/theorems/eca05d6f-68e8-51a9-911a-ed9cb3a3c100
-- title:
--   Lattice Systems: jd nat Act mul
-- statement:
--   The Lattice Systems construction uses the jd nat Act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2627-L2648
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2627-L2648

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 MvPolynomial
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)

theorem Formalism.MainNotions.G.LatticeSystems.jd_natAct_mul (A B : ∀ v, GL (Fin (P.m + 1)) (P.Qq v)) :
    P.natAct (fun v => A v * B v) = P.natAct A ∘ₗ P.natAct B := by sorry
