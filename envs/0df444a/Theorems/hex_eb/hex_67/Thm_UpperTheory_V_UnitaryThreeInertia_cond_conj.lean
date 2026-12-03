-- Prove2me | Theorems.hex_eb.hex_67.Thm_UpperTheory_V_UnitaryThreeInertia_cond_conj
-- name    : UpperTheory.V.UnitaryThreeInertia.cond_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:29:01.213601+00:00
-- url     : https://prove2.me/theorems/eb67caf7-ae3e-5f46-afa1-6ef79b13767c
-- title:
--   Unitary Three Inertia: cond conj
-- statement:
--   The Unitary Three Inertia construction uses the cond conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CondConj.lean#L44-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/CondConj.lean#L44-L73

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution
import Definitions.hex_36.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CondConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.cond_conj :
    ∀ {O : Type} [CommRing O] [IsLocalRing O] {G Γ ι : Type} [Group G] [Group Γ] (F : Frame O G Γ ι) {R : Type} [CommRing R] [IsLocalRing R] [Algebra O R] (h : GL (Fin 3) R), InHat h →
      (∀ v (r : F.D v →* GG 3 R), F.LocAt v r → F.LocAt v (conjBy h r)) ∧ ∀ r : Γ →* GG 3 R, F.Cond r → F.Cond (conjBy h r) := by sorry
