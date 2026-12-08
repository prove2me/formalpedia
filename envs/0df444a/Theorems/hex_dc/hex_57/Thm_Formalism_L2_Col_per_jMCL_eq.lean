-- Prove2me | Theorems.hex_dc.hex_57.Thm_Formalism_L2_Col_per_jMCL_eq
-- name    : Formalism.L2.Col.per_jMCL_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:16:25.432805+00:00
-- url     : https://prove2.me/theorems/dc570890-756c-57b4-8c52-a3c87cd344c6
-- title:
--   Col: per j MCL eq
-- statement:
--   The Col construction uses the per j MCL eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L243-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L243-L244

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {SG' : Finset (HeightOneSpectrum (𝓞 X.E))}
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)

theorem Formalism.L2.Col.per_jMCL_eq (z : Fin ((rowGSD W ΛM).hDim hM) → ℂ) :
    jMCL W ΛM σ₀ hσ hM z = (perDua W ΛM).jOf (ptEv W ΛM σ₀ hσ) ((rowGSD W ΛM).hB hM) z := by sorry
