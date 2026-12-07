-- Prove2me | Theorems.hex_df.hex_76.Thm_GlobalTheory_CompanionTheory_FexTheta_StdLocal_not_integral
-- name    : GlobalTheory.CompanionTheory.FexTheta.StdLocal.not_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:27.043481+00:00
-- url     : https://prove2.me/theorems/df760cd6-afcb-56c4-9049-f65d52bc921c
-- title:
--   Std Local: not integral
-- statement:
--   The Std Local construction uses the not integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLocalCoefficientValues.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardLocalCoefficientValues.lean#L55-L68

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_64.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.StdLocal
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.FexTheta.StdLocal.not_integral {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : a⁻¹ ∈ 𝒪[F]) (hb : b⁻¹ ∈ 𝒪[F]) {j : ℤ} (hj : j ≠ 0)
    (h1 : a * ((unifUnit F ^ j : Fˣ) : F) ∈ 𝒪[F])
    (h2 : b * (((unifUnit F ^ j)⁻¹ : Fˣ) : F) ∈ 𝒪[F]) : False := by sorry
