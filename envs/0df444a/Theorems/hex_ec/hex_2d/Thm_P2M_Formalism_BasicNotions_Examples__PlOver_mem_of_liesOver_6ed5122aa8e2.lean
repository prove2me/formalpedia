-- Prove2me | Theorems.hex_ec.hex_2d.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_mem_of_liesOver_6ed5122aa8e2
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_mem_of_liesOver_6ed5122aa8e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:43.215264+00:00
-- url     : https://prove2.me/theorems/ec2d27dc-1ac0-5936-a7a5-e5f21ecaafc8
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over mem of lies Over 6ed5122aa8e2: P2 M Formalism Basic Notions Examples  Pl Over mem of lies Over 6ed5122aa8e2
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over mem of lies Over 6ed5122aa8e2 construction uses the P2 M Formalism Basic Notions Examples  Pl Over mem of lies Over 6ed5122aa8e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L21-L25

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__PlOver_mem_of_liesOver_6ed5122aa8e2 {L : Type} [Field L] [NumberField L] {p : ℕ} (P : Ideal (𝓞 L))
    [h : P.LiesOver (Ideal.span {(p : ℤ)})] : ((p : ℕ) : 𝓞 L) ∈ P := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«mem_of_liesOver» := P2M_Formalism_BasicNotions_Examples__PlOver_mem_of_liesOver_6ed5122aa8e2
