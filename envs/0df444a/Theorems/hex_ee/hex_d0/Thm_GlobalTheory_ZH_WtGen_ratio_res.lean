-- Prove2me | Theorems.hex_ee.hex_d0.Thm_GlobalTheory_ZH_WtGen_ratio_res
-- name    : GlobalTheory.ZH.WtGen.ratio_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:56:23.915511+00:00
-- url     : https://prove2.me/theorems/eed0df28-c0f8-52f7-b0e9-00eaedd2ab16
-- title:
--   Wt Gen: ratio res
-- statement:
--   The Wt Gen construction uses the ratio res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureSectionRatiosGenerateFunctions.lean#L74-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureSectionRatiosGenerateFunctions.lean#L74-L107

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupAlgebraSingleOneMemOfSpan
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowEqTorus
import Definitions.hex_2e.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureSectionRatiosGenerateFunctions
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WtGen
open GlobalTheory.ZH.WtPart
variable {k : Type} [Field k] (Φ : FibPre k)

theorem GlobalTheory.ZH.WtGen.ratio_res {α : Φ.E.X} {φ φ₀ : (Φ.H 1).Sec} (hφ : Φ.Pure α φ) (hφ₀ : Φ.Pure 0 φ₀)
    {V W : Φ.E.B.left.Opens} (hV : Φ.D.q.left ⁻¹ᵁ V ≤ Out.nonzeroLocus φ₀) (hW : IsAffineOpen W)
    (hWV : W ≤ V) (l : Φ.N₀.ι) (h : W ≤ Φ.N₀.U l) {r : Γ(Φ.G.left, Φ.D.q.left ⁻¹ᵁ V)}
    (hr : IsRatio φ φ₀ _ r) : ∃ a : Γ(Φ.E.B.left, W),
      resG _ (Φ.D.q.left.preimage_mono hWV) r =
        (Φ.D.q.left.app W).hom a * mono Φ.D (Φ.ch l) W (h.trans (Φ.le l)) (Multiplicative.ofAdd α) ∧
      Φ.D.q.left ⁻¹ᵁ W ⊓ Out.nonzeroLocus φ ≤ Φ.D.q.left ⁻¹ᵁ Φ.E.B.left.basicOpen a := by sorry
