-- Prove2me | Theorems.hex_e2.hex_f1.Thm_GroundTheory_PAdicHodge_ACris_mk_logTermJ_add_sub
-- name    : GroundTheory.PAdicHodge.ACris.mk_logTermJ_add_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:21:43.548788+00:00
-- url     : https://prove2.me/theorems/e2f1e192-61b0-5ca4-9490-b431b036f587
-- title:
--   ACris: mk log Term J add sub
-- statement:
--   The ACris construction uses the mk log Term J add sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L99-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummerLog.lean#L99-L118

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
variable [CharZero K]

theorem GroundTheory.PAdicHodge.ACris.mk_logTermJ_add_sub {x δ : AInf K p} (hx : x ∈ pdIdeal K p) (hδ : δ ∈ RingHom.ker θ)
    (hz : x + δ ∈ pdIdeal K p) (n : ℕ) :
    Ideal.Quotient.mk (kerAway K p ^ 2) (logTermJ hz n : 𝔸) -
        Ideal.Quotient.mk (kerAway K p ^ 2) (logTermJ hx n : 𝔸) =
      Ideal.Quotient.mk (kerAway K p ^ 2) (algebraMap (AInf K p) 𝔸 ((-x) ^ n * δ)) := by sorry
