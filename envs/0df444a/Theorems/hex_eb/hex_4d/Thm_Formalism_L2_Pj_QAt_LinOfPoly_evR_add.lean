-- Prove2me | Theorems.hex_eb.hex_4d.Thm_Formalism_L2_Pj_QAt_LinOfPoly_evR_add
-- name    : Formalism.L2.Pj.QAt.LinOfPoly.evR_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:15:11.714134+00:00
-- url     : https://prove2.me/theorems/eb4dc4e3-1435-4d9e-be81-e1744db00792
-- title:
--   Lin Of Poly: ev R add
-- statement:
--   The Lin Of Poly construction uses the ev R add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/MaximalCuspKernels/LinOfPoly.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/MaximalCuspKernels/LinOfPoly.lean#L55-L59

import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_47.hex_78.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_PolyFr
import Definitions.hex_dc.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_LinOfPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.QAt.LinOfPoly
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.QAt.LinOfPoly.evR_add (f g : Rul Xo c) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) :
    evR Xo c (f + g) y = evR Xo c f y + evR Xo c g y := by sorry
