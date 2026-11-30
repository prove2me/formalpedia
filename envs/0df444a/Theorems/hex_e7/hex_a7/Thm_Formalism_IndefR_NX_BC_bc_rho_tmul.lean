-- Prove2me | Theorems.hex_e7.hex_a7.Thm_Formalism_IndefR_NX_BC_bc_rho_tmul
-- name    : Formalism.IndefR.NX.BC.bc_rho_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:03.732269+00:00
-- url     : https://prove2.me/theorems/e7a71a83-6de7-5b01-8b3b-338e10bc5fba
-- title:
--   BC: bc rho tmul
-- statement:
--   The BC construction uses the bc rho tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/CoreBC.lean#L144-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/CoreBC.lean#L144-L146

import Definitions.hex_b4.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_GoodPartLeTypeSubspace
import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX Formalism.IndefR.NX.BC
variable {Ks L0 : Type} [Field L0] [NumberField L0] [Field Ks] [NumberField Ks] [Algebra Ks L0]
variable (L : Type) [Field L] [NumberField L] [Algebra L0 L] [Algebra Ks L] [IsScalarTower Ks L0 L]
variable {WL : Type} [AddCommGroup WL] [Module L0 WL] [Module Ks WL] [IsScalarTower Ks L0 WL]
variable {W : (L0 →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0]
variable (A : Arith.FormsL L0 Ks WL W G0)

theorem Formalism.IndefR.NX.BC.bc_rho_tmul (g : G0) (a : L) (x : WL) :
    (bc L A).ρ g (a ⊗ₜ[L0] x : L ⊗[L0] WL) = (a ⊗ₜ[L0] (A.ρ g x) : L ⊗[L0] WL) := by sorry
