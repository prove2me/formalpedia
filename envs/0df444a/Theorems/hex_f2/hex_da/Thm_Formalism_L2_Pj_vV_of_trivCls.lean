-- Prove2me | Theorems.hex_f2.hex_da.Thm_Formalism_L2_Pj_vV_of_trivCls
-- name    : Formalism.L2.Pj.vV_of_trivCls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:38:55.316121+00:00
-- url     : https://prove2.me/theorems/f2daf5f5-a790-5cea-83ff-f9a2aa26cc3f
-- title:
--   Pj: v V of triv Cls
-- statement:
--   The Pj construction uses the v V of triv Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompTieA.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CompTieA.lean#L48-L68

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_e0.hex_d4.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTieA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.vV_of_trivCls {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (h : trivCls Xo c T io y)
    (a : c.F) (ha : a ≠ 0) : vV T.V (io a) = 0 := by sorry
