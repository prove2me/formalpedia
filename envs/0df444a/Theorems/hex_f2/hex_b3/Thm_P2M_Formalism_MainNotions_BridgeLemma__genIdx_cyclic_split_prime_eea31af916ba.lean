-- Prove2me | Theorems.hex_f2.hex_b3.Thm_P2M_Formalism_MainNotions_BridgeLemma__genIdx_cyclic_split_prime_eea31af916ba
-- name    : P2M_Formalism_MainNotions_BridgeLemma__genIdx_cyclic_split_prime_eea31af916ba
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:00:11.463131+00:00
-- url     : https://prove2.me/theorems/f2b36c67-bf9b-5fab-804e-48d11906cd98
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gen Idx cyclic split prime eea31af916ba: P2 M Formalism Main Notions Bridge Lemma  gen Idx cyclic split prime eea31af916ba
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gen Idx cyclic split prime eea31af916ba construction uses the P2 M Formalism Main Notions Bridge Lemma  gen Idx cyclic split prime eea31af916ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L116-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean#L116-L134

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_d0.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatDetSqOfCyclicDualQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LatticeGluingRadicals
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem P2M_Formalism_MainNotions_BridgeLemma__genIdx_cyclic_split_prime_eea31af916ba {A B : Submodule (𝓞 E) S.V} (hBA : B ≤ A) {T : ℕ} (hT : T.Prime) (hs : SplitsCompl E T)
    (e : (A ⧸ B.comap A.subtype) ≃ₗ[𝓞 E] (𝓞 E ⧸ Ideal.span {((T : ℕ) : 𝓞 E)})) :
    genIdxH A B = (T : ℝ) ^ finrank ℚ E := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«genIdx_cyclic_split_prime» := P2M_Formalism_MainNotions_BridgeLemma__genIdx_cyclic_split_prime_eea31af916ba
