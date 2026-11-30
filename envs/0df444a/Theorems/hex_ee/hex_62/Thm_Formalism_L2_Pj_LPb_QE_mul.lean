-- Prove2me | Theorems.hex_ee.hex_62.Thm_Formalism_L2_Pj_LPb_QE_mul
-- name    : Formalism.L2.Pj.LPb.QE_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:34:05.186657+00:00
-- url     : https://prove2.me/theorems/ee627612-e529-459a-9490-805fb47931ea
-- title:
--   LPb: QE mul
-- statement:
--   The LPb construction uses the QE mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L112-L114

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)

theorem Formalism.L2.Pj.LPb.QE_mul (p : ℕ) (e : ℤ) (hp : (p : ℤ) ∣ e ^ 2 - e + mE D) (hc : IsCoprime (1 - 2 * e) (p : ℤ)) :
    QE D p e * QE D p (1 - e) = Ideal.span {(p : 𝓞 D.host.E)} := by sorry
