-- Prove2me | Theorems.hex_f3.hex_ac.Thm_GlobalTheory_WeilUnramifiedCompare_rTensor_eq_self
-- name    : GlobalTheory.WeilUnramifiedCompare.rTensor_eq_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:26:29.951875+00:00
-- url     : https://prove2.me/theorems/f3acb0b7-dfe1-54b2-90b0-54b2b7d1b082
-- title:
--   Weil Unramified Compare: r Tensor eq self
-- statement:
--   The Weil Unramified Compare construction uses the r Tensor eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemHermitianStandardLatticeIffPairingIntegral.lean#L35-L53

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.WeilUnramifiedCompare

theorem GlobalTheory.WeilUnramifiedCompare.rTensor_eq_self {F M N ι : Type} {P : ι → Type} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [∀ t, AddCommGroup (P t)] [∀ t, Module F (P t)]
    (f : ∀ t, M →ₗ[F] P t) (g : M →ₗ[F] M) (h : ∀ m, (∀ t, f t m = 0) → g m = m)
    (z : M ⊗[F] N) (hz : ∀ t, (f t).rTensor N z = 0) : g.rTensor N z = z := by sorry
