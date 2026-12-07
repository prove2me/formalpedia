-- Prove2me | Theorems.hex_fa.hex_3e.Thm_UpperTheory_V_Ws_Lat_tcSmall
-- name    : UpperTheory.V.Ws.Lat.tcSmall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:38:54.948996+00:00
-- url     : https://prove2.me/theorems/fa3e59f5-968d-5c7b-808b-c711cacd5d4a
-- title:
--   Lat: tc Small
-- statement:
--   The Lat construction uses the tc Small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicLattices/TcSmall.lean#L42-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicLattices/TcSmall.lean#L42-L128

import Definitions.hex_ce.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicLattices_CompanionTheory
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_71.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_SmallExt
import Definitions.hex_a6.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicLattices_TcSmall
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Lat

theorem UpperTheory.V.Ws.Lat.tcSmall :
    ∀ {l : ℕ} [Fact l.Prime] (𝔞 : Amb l) {ι Γ : Type} [Group Γ] [TopologicalSpace Γ] (t : 𝔞.Kˣ × 𝔞.Kˣ) (P P' : PD ι Γ 𝔞.V),
      TConj 𝔞.toK t P P' → 𝔞.Small P → 𝔞.Small P' := by sorry
