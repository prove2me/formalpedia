-- Prove2me | Theorems.hex_e6.hex_f3.Thm_Formalism_MainNotions_G_LatticeSystems_lb_steps
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:43.042854+00:00
-- url     : https://prove2.me/theorems/e6f383eb-8e74-59a0-bace-8f72d13e43ad
-- title:
--   Lattice Systems: lb steps
-- statement:
--   The Lattice Systems construction uses the lb steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1790-L1820
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1790-L1820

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

theorem Formalism.MainNotions.G.LatticeSystems.lb_steps (G : GAtP p) (v : Fin G.P.nV) (hE : RestEdgeLat G v)
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    (∀ P ∈ Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val e.src),
      (algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • P ∈
        Hten G.O (G.P.lam0 v) (fun s => LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val e)) ∧
    (∀ P ∈ Hten G.O (G.P.lam0 v) (fun s => LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val e),
      (algebraMap G.O G.Kf G.P.w ^ Ar G.P.r (G.P.lam0 v)) • P ∈
        Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val e.tgt)) := by sorry
