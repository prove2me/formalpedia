-- Prove2me | Theorems.hex_fc.hex_6e.Thm_Formalism_L2_Pj_algPtLa_of_numPt
-- name    : Formalism.L2.Pj.algPtLa_of_numPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:31.161526+00:00
-- url     : https://prove2.me/theorems/fc6e967b-cb46-5e6a-8443-0a1527bee99f
-- title:
--   Pj: alg Pt La of num Pt
-- statement:
--   The Pj construction uses the alg Pt La of num Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L213-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L213-L213

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem Formalism.L2.Pj.algPtLa_of_numPt (hN : XoNumPt Xo c) : AlgPtLa Xo c := by sorry
