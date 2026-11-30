-- Prove2me | Theorems.hex_fa.hex_72.Thm_GlobalTheory_AddLevel_expand_alg
-- name    : GlobalTheory.AddLevel.expand_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:41:34.746774+00:00
-- url     : https://prove2.me/theorems/fa728197-5695-5bfb-8193-1e27e097be57
-- title:
--   Add Level: expand alg
-- statement:
--   The Add Level construction uses the expand alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorusCoordinateSumDifferenceAdditionFactor.lean#L20-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorusCoordinateSumDifferenceAdditionFactor.lean#L20-L54

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_31.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFactorThroughCubicalEvenIso
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubCoordMulMulInv
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.AddLevel

theorem GlobalTheory.AddLevel.expand_alg {S X : Type} [CommRing S] {n : ℕ} (s s₀ : Finset X) (F F' : Fin n → X → S) (σ σ' : Fin n → S)
    (p m : X → S) (θp θm r : S) (tx ty tp tm : X → Sˣ) (Wx Wy Wp Wm kL kM : Sˣ) (k u v : X → X → Sˣ)
    (hx : ∀ i, Wx.val ^ 2 * σ i = ∑ α ∈ s, F i α * (tx α).val)
    (hy : ∀ i, Wy.val ^ 2 * σ' i = ∑ α ∈ s, F' i α * (ty α).val)
    (hp : Wp.val ^ 1 * θp = ∑ a ∈ s₀, p a * (tp a).val) (hm : Wm.val ^ 1 * θm = ∑ a ∈ s₀, m a * (tm a).val)
    (hadd : ∑ i, σ i * σ' i = r * kL.val * (θp * θm))
    (hk : Wx ^ 2 * Wy ^ 2 * kL = kM * (Wp * Wm))
    (ht : ∀ a b, kM * (tp a * tm b) = k a b * (u a b * v a b)) :
    ∑ α ∈ s, ∑ β ∈ s, (∑ i, F i α * F' i β) * ((tx α).val * (ty β).val) =
      ∑ a ∈ s₀, ∑ b ∈ s₀, r * (k a b).val * (p a * m b) * ((u a b).val * (v a b).val) := by sorry
