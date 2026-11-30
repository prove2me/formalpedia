-- Prove2me | Theorems.hex_e4.hex_85.Thm_GlobalTheory_RealPar_DerivedAdjoint_mem_upq_of_adjZ
-- name    : GlobalTheory.RealPar.DerivedAdjoint.mem_upq_of_adjZ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:55:24.23678+00:00
-- url     : https://prove2.me/theorems/e48560be-278b-5a55-8d1e-7e13f58b2c90
-- title:
--   Derived Adjoint: mem upq of adj Z
-- statement:
--   The Derived Adjoint construction uses the mem upq of adj Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedAdjoint.lean#L48-L54

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.DerivedAdjoint
variable {p q : ℕ}

theorem GlobalTheory.RealPar.DerivedAdjoint.mem_upq_of_adjZ {X : Mat p q} (h : adjZ X = -X) : X ∈ upq p q := by sorry
