-- Prove2me | Theorems.hex_e8.hex_98.Thm_Formalism_L2_G_locAt_iw_F
-- name    : Formalism.L2.G.locAt_iw_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:00.37766+00:00
-- url     : https://prove2.me/theorems/e8983a59-9306-559b-870a-b7855ec70943
-- title:
--   G: loc At iw F
-- statement:
--   The G construction uses the loc At iw F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieWeak.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieWeak.lean#L103-L107

import Definitions.hex_71.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_WeakApproxPI
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLat
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}

theorem Formalism.L2.G.locAt_iw_F (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (B : GL (Fin D.R.k) D.host.E) (v : Fin (D.gat u w hg).P.nV) (a : D.host.F) :
    (locAt X u w hg B).iw v (algebraMap D.host.F D.host.E a) =
      ((locAt X u w hg B).eQ v).symm (algebraMap D.host.F (((locAt X u w hg B).pl v).1.adicCompletion D.host.F) a) := by sorry
