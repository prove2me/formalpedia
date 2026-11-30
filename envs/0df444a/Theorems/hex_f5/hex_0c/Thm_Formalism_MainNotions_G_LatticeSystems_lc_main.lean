-- Prove2me | Theorems.hex_f5.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_lc_main
-- name    : Formalism.MainNotions.G.LatticeSystems.lc_main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:26:01.469948+00:00
-- url     : https://prove2.me/theorems/f50c32fb-de15-5bcd-938e-7d58d07c0a67
-- title:
--   Lattice Systems: lc main
-- statement:
--   The Lattice Systems construction uses the lc main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2098-L2214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2098-L2214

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.lc_main {W Qq : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] [Field Qq] [Algebra W Qq]
    [IsFractionRing W Qq] (p n' r k : ℕ) (hp : Irreducible (p : W))
    (hcard : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n') (hp2 : 2 ≤ p) (hn : 0 < n')
    (e : Edge W Qq k) (he : IsEdge p n' r e) :
    ∃ g : Matrix (Fin k) (Fin k) Qq, IsEdgeBasis p r e g := by sorry
