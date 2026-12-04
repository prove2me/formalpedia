-- Prove2me | Theorems.hex_e3.hex_da.Thm_Formalism_L2_Col_GSD_Slice_mu_kron
-- name    : Formalism.L2.Col.GSD.Slice.mu_kron
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:58:20.851153+00:00
-- url     : https://prove2.me/theorems/e3da1af6-efdd-5a62-a20e-0b25cd6cc6fc
-- title:
--   Slice: mu kron
-- statement:
--   The Slice construction uses the mu kron property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean#L645-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean#L645-L654

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {A : Type} [Group A] [MulAction A S.D] [SMulCommClass A S.G S.D]

theorem Formalism.L2.Col.GSD.Slice.mu_kron [IsTotallyComplex K] [Fintype A] (σ : S.Slice A) (R : S.Rat) (h : S.Ok)
    (hD : ∀ d, Submodule.IsLattice K (S.Del d)) (hW0 : (S.restr σ.T).intDel ≠ ⊥)
    {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (t : Matrix β A ℤ)
    (hinj : Function.Injective (T2.kronMap K (S.restr σ.T).EqFun t)) (hdet : 0 < (t * tᵀ).det) :
    (S.toH h ((T2.piL β (S.restr σ.T).intDel).map ((σ.kron t).restrictScalars (𝓞 K)))).mu =
      (σ.WH h).mu - Real.log (((t * tᵀ).det : ℤ) : ℝ) / (Fintype.card β : ℝ) := by sorry
