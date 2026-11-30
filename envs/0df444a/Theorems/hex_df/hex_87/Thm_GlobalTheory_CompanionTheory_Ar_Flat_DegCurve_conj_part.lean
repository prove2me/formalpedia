-- Prove2me | Theorems.hex_df.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_conj_part
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.conj_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:36:05.300384+00:00
-- url     : https://prove2.me/theorems/df873033-6372-5c72-8461-adcc34e092be
-- title:
--   Deg Curve: conj part
-- statement:
--   The Deg Curve construction uses the conj part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SplitHermitianGeneratorsExist.lean#L222-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SplitHermitianGeneratorsExist.lean#L222-L233

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K : Type} [Field K] {C : ACurve K} {p : ℕ} [Fact p.Prime] [CharP K p] {O : Type}
  [CommRing O] [StarRing O] {d : ℕ} (D : ConjData C p O d) (k : Type) [Field k] [Algebra k K]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.conj_part (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) (x : TensorProduct ℤ k O)
    (hx : IsIdempotentElem x) :
    subDeg C D.H (LinearMap.range (act k D.ρH x)) =
      subDeg C (frobLat C p D.lie) (LinearMap.range (act k (toEnd (twist p D.ρ)) x)) +
      subDeg C (frobLat C p (dotDual C D.lie))
        (LinearMap.range (act k (toEnd (twist p (conjT D.ρ))) x)) := by sorry
