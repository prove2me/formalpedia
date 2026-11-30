-- Prove2me | Theorems.hex_ed.hex_25.Thm_Formalism_L2_PjFree_tanLin_eq
-- name    : Formalism.L2.PjFree.tanLin_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:42:01.064565+00:00
-- url     : https://prove2.me/theorems/ed25b397-5b4e-5ac4-8fa0-72f54f5feab4
-- title:
--   Pj Free: tan Lin eq
-- statement:
--   The Pj Free construction uses the tan Lin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FreeBridgeU.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FreeBridgeU.lean#L68-L68

import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_2d.hex_28.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllFree
import Definitions.hex_36.hex_02.Def_Formalism_LocalToGlobal_ProjectiveLattices_UniqFree
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatIndep
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_9c.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridgeU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PjFree
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj (Rul)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable (Xo c)

theorem Formalism.L2.PjFree.tanLin_eq : @PjFree.TanLin = @Formalism.L2.Pj.TanLin := by sorry
