-- Prove2me | Theorems.hex_f2.hex_5f.Thm_GlobalTheory_HeatDescend_dlg_pull
-- name    : GlobalTheory.HeatDescend.dlg_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:05:12.834822+00:00
-- url     : https://prove2.me/theorems/f25f0df8-b554-5145-8289-3f73dc666854
-- title:
--   Heat Descend: dlg pull
-- statement:
--   The Heat Descend construction uses the dlg pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerDescentOfTorusInvariantLifts.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerDescentOfTorusInvariantLifts.lean#L93-L102

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePullbackOfRaynaudTorusWeightZeroStatement
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerDescentOfTorusInvariantLifts
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatDescend
open GlobalTheory.KS
variable {R : Type} [CommRing R] {G B : Over (Sp R)} (q : G ⟶ B)

theorem GlobalTheory.HeatDescend.dlg_pull {g : ℕ} (L : LB B.left) (δ : Fld G.left) (e : Fin g → Fld B.left) (he : ∀ c, IsField ⊤ (e c))
    (p : Fin g → R) (hδ : ∀ (V : B.left.Opens) (W : G.left.Opens), W ≤ q.left ⁻¹ᵁ V → ∀ f : Γ(B.left, V),
      δ W (pbT q.left f W) = ∑ c, constFn G.hom W (p c) * pbT q.left (e c V f) W)
    (i i' : L.ι) (O : B.left.Opens) (h : O ≤ L.U i ⊓ L.U i') :
    dlg G q.left L δ i i' (q.left ⁻¹ᵁ O) =
      ∑ c, constFn G.hom _ (p c) * pbT q.left (dlg B (𝟙 _) L (e c) i i' O) (q.left ⁻¹ᵁ O) := by sorry
