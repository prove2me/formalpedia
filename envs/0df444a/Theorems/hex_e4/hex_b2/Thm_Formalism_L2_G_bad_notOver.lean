-- Prove2me | Theorems.hex_e4.hex_b2.Thm_Formalism_L2_G_bad_notOver
-- name    : Formalism.L2.G.bad_notOver
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:16.281821+00:00
-- url     : https://prove2.me/theorems/e4b25a22-0cf5-5fd2-b406-0484c728ea52
-- title:
--   G: bad not Over
-- statement:
--   The G construction uses the bad not Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePtOneRec.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePtOneRec.lean#L71-L79

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)

theorem Formalism.L2.G.bad_notOver (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (w' : HeightOneSpectrum (𝓞 D.host.F)) (hw : w' ∈ badG D) : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ w'.asIdeal := by sorry
