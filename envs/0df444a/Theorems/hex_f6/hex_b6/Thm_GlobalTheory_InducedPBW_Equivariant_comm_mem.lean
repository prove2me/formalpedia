-- Prove2me | Theorems.hex_f6.hex_b6.Thm_GlobalTheory_InducedPBW_Equivariant_comm_mem
-- name    : GlobalTheory.InducedPBW.Equivariant.comm_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:41.136057+00:00
-- url     : https://prove2.me/theorems/f6b6a52d-f73b-5808-ba1c-a95d51261866
-- title:
--   Equivariant: comm mem
-- statement:
--   The Equivariant construction uses the comm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L77-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L77-L101

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Equivariant
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)

theorem GlobalTheory.InducedPBW.Equivariant.comm_mem (h : SymbolCongr act) (Y : Mat p q) (v : V) (a : List (PIx p q)) :
    ∀ b : List (Mat p q),
      cls act v ((b.map (ugι p q)).prod *
        (ugι p q Y * ((a.map unitP).map (ugι p q)).prod -
          ((a.map unitP).map (ugι p q)).prod * ugι p q Y)) -
      cls act v (symU p q ((b.map pLin).prod * kOnS Y (a.map MvPolynomial.X).prod)) ∈
        indFlt act (b.length + a.length) := by sorry
