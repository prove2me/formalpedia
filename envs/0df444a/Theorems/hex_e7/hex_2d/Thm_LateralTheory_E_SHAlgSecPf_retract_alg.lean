-- Prove2me | Theorems.hex_e7.hex_2d.Thm_LateralTheory_E_SHAlgSecPf_retract_alg
-- name    : LateralTheory.E.SHAlgSecPf.retract_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:27.161818+00:00
-- url     : https://prove2.me/theorems/e72d5229-4624-551f-bfbe-908ee11da6a3
-- title:
--   SHAlg Sec Pf: retract alg
-- statement:
--   The SHAlg Sec Pf construction uses the retract alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHAlgSecPf.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHAlgSecPf.lean#L9-L33

import Definitions.hex_d7.hex_9f.Def_Development_EtaleCohomology_EtaleSheaves_SHSectionPf
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_2c.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_SHAlgSecPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.SHAlgSecPf

theorem LateralTheory.E.SHAlgSecPf.retract_alg {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [Algebra.Etale A R] (Q : Ideal R) [Q.IsPrime]
    (hQ : (Q.comap (algebraMap A R)).IsMaximal) : Nonempty (R →ₐ[A] A) := by sorry
