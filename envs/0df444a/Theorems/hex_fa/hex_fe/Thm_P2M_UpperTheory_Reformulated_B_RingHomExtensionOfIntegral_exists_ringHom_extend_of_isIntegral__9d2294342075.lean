-- Prove2me | Theorems.hex_fa.hex_fe.Thm_P2M_UpperTheory_Reformulated_B_RingHomExtensionOfIntegral_exists_ringHom_extend_of_isIntegral__9d2294342075
-- name    : P2M_UpperTheory_Reformulated_B_RingHomExtensionOfIntegral_exists_ringHom_extend_of_isIntegral__9d2294342075
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:17.565393+00:00
-- url     : https://prove2.me/theorems/fafe5f81-f134-5935-8190-fa76a8cabc88
-- title:
--   P2 M Upper Theory Reformulated B Ring Hom Extension Of Integral exists ring Hom extend of is Integral  9d2294342075: P2 M Upper Theory Reformulated B Ring Hom Extension Of Integral exists ring Hom ext
-- statement:
--   The P2 M Upper Theory Reformulated B Ring Hom Extension Of Integral exists ring Hom extend of is Integral  9d2294342075 construction uses the P2 M Upper Theory Reformulated B Ring Hom Extension Of Integral exists ring Hom extend of is Integral  9d2294342075 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsRingHomExtendOfIsIntegral.lean#L3-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsRingHomExtendOfIsIntegral.lean#L3-L36

import Mathlib
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_RingHomExtensionOfIntegral_exists_ringHom_extend_of_isIntegral__9d2294342075.{u_1, u_2, u_3} :
    ∀ {R : Type u_1} {S : Type u_2} {K : Type u_3} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : Field K]
      [IsAlgClosed K] [inst_4 : Algebra R S] [Algebra.IsIntegral R S],
      Function.Injective (⇑(Algebra.algebraMap R S) : R → S) →
        ∀ (f : R →+* K), ∃ (g : S →+* K), ∀ (r : R), (g : S → K) ((Algebra.algebraMap R S : R → S) r) = (f : R → K) r := by sorry

alias «UpperTheory».«Reformulated».«B».«RingHomExtensionOfIntegral».«exists_ringHom_extend_of_isIntegral».«» := P2M_UpperTheory_Reformulated_B_RingHomExtensionOfIntegral_exists_ringHom_extend_of_isIntegral__9d2294342075
