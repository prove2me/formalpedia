-- Prove2me | Theorems.hex_ed.hex_1b.Thm_PositivityTheory_Xgn_A_pull_flagpair_repr_bc
-- name    : PositivityTheory.Xgn.A_pull_flagpair.repr_bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:57:48.145812+00:00
-- url     : https://prove2.me/theorems/ed1b82b5-78cc-58a9-9679-eb8d4160ce1d
-- title:
--   A pull flagpair: repr bc
-- statement:
--   The A pull flagpair construction uses the repr bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPullFlagpair.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XPullFlagpair.lean#L58-L68

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_1b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFrameBaseExtensionStatement
import Definitions.hex_f3.hex_7b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullFlagpair
import Theorems.hex_08.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagFrame_repr_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pull_flagpair

theorem PositivityTheory.Xgn.A_pull_flagpair.repr_bc {Ω Ω₁ : Type} [Field Ω] [Field Ω₁] [Algebra Ω Ω₁] {N : ℕ}
    {V : Type} [AddCommGroup V] [Module Ω V]
    {V₁ : Type} [AddCommGroup V₁] [Module Ω₁ V₁] [Module Ω V₁] [IsScalarTower Ω Ω₁ V₁]
    (bc : V →ₗ[Ω] V₁) (w : Module.Basis (Fin N) Ω V) (w₁ : Module.Basis (Fin N) Ω₁ V₁)
    (hw : ∀ i, w₁ i = bc (w i)) (v : V) (j : Fin N) :
    w₁.repr (bc v) j = algebraMap Ω Ω₁ (w.repr v j) := by sorry
