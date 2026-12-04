-- Prove2me | Theorems.hex_ea.hex_d0.Thm_GlobalTheory_CompanionTheory_JSBound_whit_of_isFunctional
-- name    : GlobalTheory.CompanionTheory.JSBound.whit_of_isFunctional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:23:43.558489+00:00
-- url     : https://prove2.me/theorems/ead0f908-f384-555e-a6fd-845933249b52
-- title:
--   JSBound: whit of is Functional
-- statement:
--   The JSBound construction uses the whit of is Functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUnipBOfMemUnipotent.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUnipBOfMemUnipotent.lean#L74-L80

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_07.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUnipBOfMemUnipotent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GroundTheory.Automorphic Matrix
open scoped ValuativeRel
open PositivityTheory.JacquetShalikaLocal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.JSBound.whit_of_isFunctional {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} {ψ₁ : AddChar F Circle} {l : Module.Dual ℂ V}
    (h : GlobalTheory.Whittaker.IsFunctional ψ₁ ρ l) : Whit ρ (Circle.coeHom.compAddChar ψ₁) l := by sorry
