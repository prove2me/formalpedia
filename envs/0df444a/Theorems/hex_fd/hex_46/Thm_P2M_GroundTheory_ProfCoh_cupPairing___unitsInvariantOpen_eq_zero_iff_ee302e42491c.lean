-- Prove2me | Theorems.hex_fd.hex_46.Thm_P2M_GroundTheory_ProfCoh_cupPairing___unitsInvariantOpen_eq_zero_iff_ee302e42491c
-- name    : P2M_GroundTheory_ProfCoh_cupPairing___unitsInvariantOpen_eq_zero_iff_ee302e42491c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:56.627699+00:00
-- url     : https://prove2.me/theorems/fd46db1f-a0e5-53fb-9ff2-68c80bd5f4a3
-- title:
--   P2 M Ground Theory Prof Coh cup Pairing   units Invariant Open eq zero iff ee302e42491c: P2 M Ground Theory Prof Coh cup Pairing   units Invariant Open eq zero iff ee302e42491c
-- statement:
--   The P2 M Ground Theory Prof Coh cup Pairing   units Invariant Open eq zero iff ee302e42491c construction uses the P2 M Ground Theory Prof Coh cup Pairing   units Invariant Open eq zero iff ee302e42491c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L225-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L225-L252

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}

theorem P2M_GroundTheory_ProfCoh_cupPairing___unitsInvariantOpen_eq_zero_iff_ee302e42491c (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K))
    (z : cocycles (zmodRep.{0} (U : Subgroup Gal(Ksep/K)) n) 1)
    (a : (fixedField (U : Subgroup Gal(Ksep/K)))ˣ) :
    cupPairing (zmodMulPairing n (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n))
        (nsmul_res_galRootsOfUnity_eq_zero hn _)) (show 1 + 1 = 2 from rfl) (cohomologyπ _ 1 z)
        ((δ (kummerSeqOpen_shortExact hn (U : Subgroup Gal(Ksep/K))) 0 1 rfl).hom
          ((H0Iso _).inv.hom (unitsInvariantOpen (U : Subgroup Gal(Ksep/K)) a))) = 0 ↔
      ∃ y : fixedField (charKer (charAdd (openChar n U z))),
        Algebra.norm (fixedField (U : Subgroup Gal(Ksep/K))) y =
          (a : fixedField (U : Subgroup Gal(Ksep/K))) := by sorry

alias «GroundTheory».«ProfCoh».«cupPairing_δ_unitsInvariantOpen_eq_zero_iff» := P2M_GroundTheory_ProfCoh_cupPairing___unitsInvariantOpen_eq_zero_iff_ee302e42491c
