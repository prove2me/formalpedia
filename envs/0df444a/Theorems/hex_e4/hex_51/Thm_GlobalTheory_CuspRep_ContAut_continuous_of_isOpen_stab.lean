-- Prove2me | Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
-- name    : GlobalTheory.CuspRep.ContAut.continuous_of_isOpen_stab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:06:01.05031+00:00
-- url     : https://prove2.me/theorems/e45190f4-6548-58a6-89bd-52443ee96d4b
-- title:
--   Cont Aut: continuous of is Open stab
-- statement:
--   The Cont Aut construction uses the continuous of is Open stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean#L29-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOfIsOpenStab.lean#L29-L46

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Topology Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.ContAut
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)

theorem GlobalTheory.CuspRep.ContAut.continuous_of_isOpen_stab : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a),
    IsOpen {k | finRep E a k φ = φ} → Continuous φ.1 := by sorry
