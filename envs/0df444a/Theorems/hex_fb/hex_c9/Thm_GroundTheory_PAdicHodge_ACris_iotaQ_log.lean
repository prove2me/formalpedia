-- Prove2me | Theorems.hex_fb.hex_c9.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_log
-- name    : GroundTheory.PAdicHodge.ACris.iotaQ_log
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:53:26.330559+00:00
-- url     : https://prove2.me/theorems/fbc9bc25-16f2-5741-8274-8cfc0206fd80
-- title:
--   ACris: iota Q log
-- statement:
--   The ACris construction uses the iota Q log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisBdRGalois.lean#L72-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisBdRGalois.lean#L72-L96

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
set_option maxHeartbeats 2000000

theorem GroundTheory.PAdicHodge.ACris.iotaQ_log {x : AInf K p} (hx : x ∈ RingHom.ker (fontaineTheta (normInteger K) p)) (m : ℕ) :
    iotaQ K p m (log hx) = Ideal.Quotient.mk (kerAway K p ^ m)
      (∑ n ∈ Finset.range m, (logTermZero hx n : Localization.Away (p : AInf K p))) := by sorry
