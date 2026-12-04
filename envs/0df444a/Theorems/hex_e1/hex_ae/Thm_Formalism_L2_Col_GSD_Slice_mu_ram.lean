-- Prove2me | Theorems.hex_e1.hex_ae.Thm_Formalism_L2_Col_GSD_Slice_mu_ram
-- name    : Formalism.L2.Col.GSD.Slice.mu_ram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:59:28.052287+00:00
-- url     : https://prove2.me/theorems/e1aece36-bee7-5ab7-adc0-7e79ed29baa9
-- title:
--   Slice: mu ram
-- statement:
--   The Slice construction uses the mu ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean#L773-L785
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean#L773-L785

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
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] [MulAction (∀ i, G i) S.D] [SMulCommClass (∀ i, G i) S.G S.D]

theorem Formalism.L2.Col.GSD.Slice.mu_ram [IsTotallyComplex K] (σ : S.Slice (∀ i, G i)) (R : S.Rat) (h : S.Ok)
    (hD : ∀ d, Submodule.IsLattice K (S.Del d))
    (hN : ∀ (b : ∀ i, G i) (d : S.D), S.Del (b • d) = S.Del d) (hS0 : S.intDel ≠ ⊥)
    (h2 : ∀ i, 1 < Fintype.card (G i)) (U : Submodule K S.EqFun)
    (hU : U.map (σ.split : S.EqFun →ₗ[K] ((∀ i, G i) → (S.restr σ.T).EqFun)) =
      RamFun.ramFun K G (S.restr σ.T).EqFun) :
    (S.toH h (S.intDel ⊓ U.restrictScalars (𝓞 K))).mu = (S.toH h S.intDel).mu -
      Real.log (((T2.szGram G).det : ℤ) : ℝ) / (Fintype.card (T2.SzIdx G) : ℝ) := by sorry
