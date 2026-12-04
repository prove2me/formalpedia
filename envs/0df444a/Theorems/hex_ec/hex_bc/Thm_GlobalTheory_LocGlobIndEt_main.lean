-- Prove2me | Theorems.hex_ec.hex_bc.Thm_GlobalTheory_LocGlobIndEt_main
-- name    : GlobalTheory.LocGlobIndEt.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:21:50.539094+00:00
-- url     : https://prove2.me/theorems/ecbc5d00-1c6b-51a5-ba0a-7fd4df92c978
-- title:
--   Loc Glob Ind Et: main
-- statement:
--   The Loc Glob Ind Et construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyLocalToGlobalAffineIndEtale.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyLocalToGlobalAffineIndEtale.lean#L25-L40

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleEquivalenceSchemeOfStrictlyHenselianStalksStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
import Definitions.hex_5a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalAffineIndEtale
import Theorems.hex_2a.hex_51.Thm_GlobalTheory_EtC_BcCoprod_main
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_EtC_Descent_main
import Theorems.hex_da.hex_a6.Thm_GlobalTheory_EtC_FreeCofan_main
import Theorems.hex_4d.hex_df.Thm_GlobalTheory_EtC_FreeHom_main
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_28.hex_48.Thm_GlobalTheory_EtC_HCEqv_main
import Theorems.hex_00.hex_ab.Thm_GlobalTheory_EtC_HCZero_main
import Theorems.hex_c0.hex_b9.Thm_GlobalTheory_EtC_HCofan_main
import Theorems.hex_df.hex_38.Thm_GlobalTheory_EtC_LocGlobSp_main
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_EtC_RingContH_main
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_EtC_RingCont_main
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.LocGlobIndEt

theorem GlobalTheory.LocGlobIndEt.main : ∀ (q : ℕ) (B : Type) [CommRing B] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of B)) [QuasiCompact f]
    [QuasiSeparated f], IsUnit (q : B) → ∀ i : ℤ, (∀ (A : Type) [CommRing A] [Algebra B A], SH A → IndEt B A →
      Eqv _ (sch.map (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B A))))) (tw q i)) →
    Eqv _ (sch.map f) (tw q i) := by sorry
