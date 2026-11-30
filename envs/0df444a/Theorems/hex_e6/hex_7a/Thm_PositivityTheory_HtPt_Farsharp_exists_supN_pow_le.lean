-- Prove2me | Theorems.hex_e6.hex_7a.Thm_PositivityTheory_HtPt_Farsharp_exists_supN_pow_le
-- name    : PositivityTheory.HtPt.Farsharp.exists_supN_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:13.887975+00:00
-- url     : https://prove2.me/theorems/e67a22a4-2418-5811-ab28-5bcd880eb34c
-- title:
--   Farsharp: exists sup N pow le
-- statement:
--   The Farsharp construction uses the exists sup N pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpA.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FarsharpA.lean#L114-L128

import Mathlib
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_bd.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FarsharpA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra WithConv GlobalTheory.GroupLikeDerivation
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Farsharp
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {O : Type} [CommRing O] [Algebra O C] (hO : ∀ o : O, ‖algebraMap O C o‖ ≤ 1)
  {M : Type} [AddCommGroup M] [Module O M]
include hO

theorem PositivityTheory.HtPt.Farsharp.exists_supN_pow_le [Module.Finite O M] [Coalgebra O M]
    [IsCocomm O M] {y : WithConv (M →ₗ[O] C)} (hy : IsIntegral O y) :
    ∃ K : ℝ, ∀ k : ℕ, supN (y ^ k) ≤ K := by sorry
