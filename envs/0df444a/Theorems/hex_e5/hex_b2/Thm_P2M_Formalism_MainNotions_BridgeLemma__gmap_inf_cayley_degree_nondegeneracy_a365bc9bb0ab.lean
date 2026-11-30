-- Prove2me | Theorems.hex_e5.hex_b2.Thm_P2M_Formalism_MainNotions_BridgeLemma__gmap_inf_cayley_degree_nondegeneracy_a365bc9bb0ab
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gmap_inf_cayley_degree_nondegeneracy_a365bc9bb0ab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:00:00.319861+00:00
-- url     : https://prove2.me/theorems/e5b24098-61f5-55a6-9427-9e4864eb7558
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gmap inf cayley degree nondegeneracy a365bc9bb0ab: P2 M Formalism Main Notions Bridge Lemma  gmap inf cayley degree nondegeneracy a365bc9bb0ab
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gmap inf cayley degree nondegeneracy a365bc9bb0ab construction uses the P2 M Formalism Main Notions Bridge Lemma  gmap inf cayley degree nondegeneracy a365bc9bb0ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L15-L19

import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__gmap_inf_cayley_degree_nondegeneracy_a365bc9bb0ab {V : Type} [AddCommGroup V] [Module D.host.E V] [Module (𝓞 D.host.E) V]
    [IsScalarTower (𝓞 D.host.E) D.host.E V] (g : V ≃ₗ[D.host.E] V) (A B : Submodule (𝓞 D.host.E) V) :
    gmap g (A ⊓ B) = gmap g A ⊓ gmap g B := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gmap_inf_cayley_degree_nondegeneracy» := P2M_Formalism_MainNotions_BridgeLemma__gmap_inf_cayley_degree_nondegeneracy_a365bc9bb0ab
