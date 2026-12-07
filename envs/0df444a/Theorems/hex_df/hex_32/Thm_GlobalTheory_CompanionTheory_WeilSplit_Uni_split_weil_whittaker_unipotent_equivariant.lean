-- Prove2me | Theorems.hex_df.hex_32.Thm_GlobalTheory_CompanionTheory_WeilSplit_Uni_split_weil_whittaker_unipotent_equivariant
-- name    : GlobalTheory.CompanionTheory.WeilSplit.Uni.split_weil_whittaker_unipotent_equivariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:02.204214+00:00
-- url     : https://prove2.me/theorems/df32757e-8464-557e-91dd-381f5000fb80
-- title:
--   Uni: split weil whittaker unipotent equivariant
-- statement:
--   The Uni construction uses the split weil whittaker unipotent equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilWhittakerLeftUnipotent.lean#L56-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilWhittakerLeftUnipotent.lean#L56-L90

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_5e.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilWhittakerLeftUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open Ad3 Ad3.K GlobalTheory.CompanionTheory.WeilSplit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSplit GlobalTheory.CompanionTheory.WeilSplit.Uni
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WeilSplit.Uni.split_weil_whittaker_unipotent_equivariant (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle) (c₁ c₂ : Fˣ →* ℂˣ) (Φ : F × F → ℂ) (x : F)
    (g : GL (Fin 2) F) :
    GL2LocalData.WcS χ c₁ c₂ Φ (uni2 x * g) = (χ x : ℂ) * GL2LocalData.WcS χ c₁ c₂ Φ g := by sorry
