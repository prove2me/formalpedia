-- Prove2me | Theorems.hex_ec.hex_5b.Thm_GlobalTheory_GLp_Model_isParVec_tame
-- name    : GlobalTheory.GLp.Model.isParVec_tame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:06:59.322923+00:00
-- url     : https://prove2.me/theorems/ec5b667e-615b-5573-b705-f8b97bab92d4
-- title:
--   Model: is Par Vec tame
-- statement:
--   The Model construction uses the is Par Vec tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PadicIntGLSmulMemPrincipalCongruenceFixed.lean#L171-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PadicIntGLSmulMemPrincipalCongruenceFixed.lean#L171-L190

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Model
open Polynomial GlobalTheory.GLq GlobalTheory.GLp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GLp.Model.isParVec_tame (χ χ' : (ZMod g)ˣ →* ℂˣ) (v : ℂ) (hv : v ≠ 0) :
    IsParVec (detRep 2 (tame χ)) 1 1 χ' v ↔ χ' = χ := by sorry
