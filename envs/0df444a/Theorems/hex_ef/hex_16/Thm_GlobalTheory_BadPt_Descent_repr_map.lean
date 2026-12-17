-- Prove2me | Theorems.hex_ef.hex_16.Thm_GlobalTheory_BadPt_Descent_repr_map
-- name    : GlobalTheory.BadPt.Descent.repr_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:36:28.045608+00:00
-- url     : https://prove2.me/theorems/ef16805e-d1b3-51c4-9880-c5ee6ee1a8ea
-- title:
--   Descent: repr map
-- statement:
--   The Descent construction uses the repr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionCompleteToDvr.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionCompleteToDvr.lean#L57-L61

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_5f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionCompleteToDvr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullback_map_app_pullbackSections pullbackSections_smul)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.Descent
variable {R S K L : Type} [CommRing R] [CommRing S] [CommRing K] [CommRing L]
  {H H' : Type} [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module L H']
variable {φ : R →+* K} {ψ : S →+* L} {θ : K →+* L} {n : ℕ} {e : Module.Basis (Fin n) K H}
  {e' : Module.Basis (Fin n) L H'} {j : H →+ H'}

theorem GlobalTheory.BadPt.Descent.repr_map (hj : ∀ (c : K) x, j (c • x) = θ c • j x) (he : ∀ i, j (e i) = e' i) (x : H) (i : Fin n) :
    e'.repr (j x) i = θ (e.repr x i) := by sorry
