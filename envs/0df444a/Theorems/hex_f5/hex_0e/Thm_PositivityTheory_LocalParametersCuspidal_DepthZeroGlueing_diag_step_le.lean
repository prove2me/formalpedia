-- Prove2me | Theorems.hex_f5.hex_0e.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_diag_step_le
-- name    : PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.diag_step_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:44:42.90193+00:00
-- url     : https://prove2.me/theorems/f50e38e2-8e6d-5904-a6a3-356d873aa8ad
-- title:
--   Depth Zero Glueing: diag step le
-- statement:
--   The Depth Zero Glueing construction uses the diag step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/SuperDiagUSingle.lean#L259-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/SuperDiagUSingle.lean#L259-L296

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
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
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.diag_step_le {M : ℕ} {ψ : AddChar k Circle} (hψ : IsLevelOne ψ)
    (ρ : Representation ℂ (GL (Fin (M + 1)) k) V) {l : Module.Dual ℂ V} (hl : IsFunctional ψ ρ l)
    {w : V} (hw : w ∈ fixed ρ (KOne k (Fin (M + 1)))) (τ : Fin (M + 1) → kˣ)
    (h : l (ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) w) ≠ 0) (p : Fin M) :
    valuation k (τ p.castSucc : k) ≤ valuation k (τ p.succ : k) := by sorry
