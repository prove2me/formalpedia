-- Prove2me | Theorems.hex_e6.hex_3f.Thm_GlobalTheory_Henselisation_StageHensel_trans_algebraMap_eq_of_comp
-- name    : GlobalTheory.Henselisation.StageHensel.trans_algebraMap_eq_of_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:47.505318+00:00
-- url     : https://prove2.me/theorems/e63fee4e-7934-582c-bc8e-06b103b5b8c7
-- title:
--   Stage Hensel: trans algebra Map eq of comp
-- statement:
--   The Stage Hensel construction uses the trans algebra Map eq of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeIsRootOfSimpleRootPointedEtaleNbhd.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeIsRootOfSimpleRootPointedEtaleNbhd.lean#L15-L31

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeIsRootOfSimpleRootPointedEtaleNbhd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Henselisation
open GlobalTheory.Henselisation.StageHensel
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.Henselisation.StageHensel.trans_algebraMap_eq_of_comp {i j : EtNbhd R} (hij : i ≤ j) (φ : i.A →ₐ[R] j.A)
    (hφ : j.pt.comp φ = i.pt) (a : i.A) :
    EtNbhd.trans hij (algebraMap i.A i.B a) = algebraMap j.A j.B (φ a) := by sorry
